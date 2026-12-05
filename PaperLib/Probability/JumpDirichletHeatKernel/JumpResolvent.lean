module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpGreenTime
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSmallTime

/-!
# Pointwise Whole-Space Resolvents for Jump Dirichlet Kernels

Constructs the pointwise whole-space semigroup `pointwiseSemigroup` and $\lambda$-resolvent
`pointwiseResolvent` for the canonical jump heat kernel `pCan`, establishes their basic
measurability, boundedness, linearity, semigroup, and resolvent-identity properties, and connects
`pointwiseResolvent` to the Green resolvent kernel and Green potential as $\lambda \to 0^+$.

## Main definitions

* `ProbabilityTheory.pointwiseSemigroup`: pointwise whole-space semigroup action $P_t f(x)$.
* `ProbabilityTheory.pointwiseResolvent`: pointwise whole-space $\lambda$-resolvent
  $R_\lambda f(x) = \int_0^\infty e^{-\lambda t} P_t f(x)\,dt$.

## Main results

* `ProbabilityTheory.pointwiseSemigroup_semigroup`: Chapman–Kolmogorov semigroup identity for
  `pointwiseSemigroup`.
* `ProbabilityTheory.pointwiseResolvent_remainder`: remainder formula splitting $R_\lambda f(x)$
  at time $t > 0$.
* `ProbabilityTheory.pointwiseResolvent_sub_add`: resolvent identity relating $R_\lambda$ and
  $R_{\lambda + c}$.
* `ProbabilityTheory.pointwiseResolvent_eq_integral_greenResolventKernel`: kernel representation
  of `pointwiseResolvent` via `greenResolventKernel`.
* `ProbabilityTheory.tendsto_pointwiseResolvent_zero`: convergence of `pointwiseResolvent` to
  the Green potential as $\lambda \to 0^+$ in the transient regime for continuous compactly
  supported functions.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section PointwiseResolvent

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise whole-space semigroup action $P_t f(x) = \int p_{\mathrm{can}}(t, x, z) f(z)\,dz$. -/
noncomputable def pointwiseSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, pCan hadm t x z * f z

/-- Pointwise whole-space $\lambda$-resolvent
$R_\lambda f(x) = \int_0^\infty e^{-\lambda t} P_t f(x)\,dt$. -/
noncomputable def pointwiseResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x

lemma measurable_pointwiseSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ pointwiseSemigroup hadm q.1 f q.2) := by
  have hm : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm p.1.1 p.1.2 p.2 * f p.2) :=
    ((measurable_pCan hadm).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hf.comp measurable_snd)
  simpa only [pointwiseSemigroup] using hm.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_pointwiseResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (lam : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (pointwiseResolvent hadm lam f) := by
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.exp (-(lam * q.2)) * pointwiseSemigroup hadm q.2 f q.1) :=
    ((measurable_const.mul measurable_snd).neg.exp).mul
      ((measurable_pointwiseSemigroup hadm hf).comp (measurable_snd.prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma pCan_mul_integrable (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) :
    Integrable (fun z ↦ pCan hadm t x z * f z) volume := by
  have hm : Measurable (fun z ↦ pCan hadm t x z * f z) :=
    ((measurable_pCan hadm).comp
      ((measurable_const (a := t)).prodMk
        ((measurable_const (a := x)).prodMk measurable_id))).mul hf_meas
  refine ((pCan_integrable hadm ht x).const_mul M).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x z), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf_bdd z) (pCan_nonneg hadm t x z)

lemma abs_pointwiseSemigroup_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (_hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    |pointwiseSemigroup hadm t f x| ≤ M := by
  have hint := pCan_mul_integrable hadm ht x hf_meas hf_bdd
  calc |pointwiseSemigroup hadm t f x|
      ≤ ∫ z, ‖pCan hadm t x z * f z‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ z, pCan hadm t x z * M := by
        refine integral_mono hint.norm ((pCan_integrable hadm ht x).mul_const M) fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x z)]
        exact mul_le_mul_of_nonneg_left (hf_bdd z) (pCan_nonneg hadm t x z)
    _ = M := by
        rw [integral_mul_const, integral_pCan_eq_one hadm ht x, one_mul]

lemma pointwiseSemigroup_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (t : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ pointwiseSemigroup hadm t f x :=
  integral_nonneg fun z ↦ mul_nonneg (pCan_nonneg hadm t x z) (hf_nn z)

lemma pointwiseSemigroup_mono (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bdd : ∀ z, |g z| ≤ Mg)
    (hle : ∀ z, f z ≤ g z) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseSemigroup hadm t f x ≤ pointwiseSemigroup hadm t g x :=
  integral_mono (pCan_mul_integrable hadm ht x hf_meas hf_bdd)
    (pCan_mul_integrable hadm ht x hg_meas hg_bdd)
    fun z ↦ mul_le_mul_of_nonneg_left (hle z) (pCan_nonneg hadm t x z)

lemma pointwiseSemigroup_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bdd : ∀ z, |g z| ≤ Mg)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseSemigroup hadm t (fun z ↦ f z + g z) x =
      pointwiseSemigroup hadm t f x + pointwiseSemigroup hadm t g x := by
  dsimp only [pointwiseSemigroup]
  simp_rw [mul_add]
  exact integral_add (pCan_mul_integrable hadm ht x hf_meas hf_bdd)
    (pCan_mul_integrable hadm ht x hg_meas hg_bdd)

lemma pointwiseSemigroup_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bdd : ∀ z, |g z| ≤ Mg)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseSemigroup hadm t (fun z ↦ f z - g z) x =
      pointwiseSemigroup hadm t f x - pointwiseSemigroup hadm t g x := by
  dsimp only [pointwiseSemigroup]
  simp_rw [mul_sub]
  exact integral_sub (pCan_mul_integrable hadm ht x hf_meas hf_bdd)
    (pCan_mul_integrable hadm ht x hg_meas hg_bdd)

lemma pointwiseSemigroup_const_mul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (t c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseSemigroup hadm t (fun z ↦ c * f z) x =
      c * pointwiseSemigroup hadm t f x := by
  dsimp only [pointwiseSemigroup]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)

lemma integrableOn_exp_Ioi_val {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) = lam⁻¹ := by
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t))) = fun t ↦ Real.exp ((-lam) * t) := by
    ext t; ring_nf
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Ioi 0) volume := by
    rw [heq]
    exact integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0
  refine ⟨hint, ?_⟩
  rw [heq, integral_exp_mul_Ioi (by linarith) 0]
  simp [div_eq_mul_inv]

lemma integrableOn_exp_pointwiseSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x)
      (Ioi 0) volume := by
  have hm : Measurable (fun t : ℝ ↦ Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) :=
    ((measurable_const.mul measurable_id).neg.exp).mul
      ((measurable_pointwiseSemigroup hadm hf_meas).comp (measurable_id.prodMk measurable_const))
  refine ((integrableOn_exp_Ioi_val hlam).1.mul_const M).mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_pointwiseSemigroup_le hadm ht x hf_meas hM hf_bdd)
    (Real.exp_pos _).le

lemma abs_pointwiseResolvent_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    |pointwiseResolvent hadm lam f x| ≤ M / lam := by
  have hint := integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hM hf_bdd x
  calc |pointwiseResolvent hadm lam f x|
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * M := by
        refine setIntegral_mono_on hint.norm ((integrableOn_exp_Ioi_val hlam).1.mul_const M)
          measurableSet_Ioi fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (abs_pointwiseSemigroup_le hadm ht x hf_meas hM hf_bdd)
          (Real.exp_pos _).le
    _ = M / lam := by
        rw [integral_mul_const, (integrableOn_exp_Ioi_val hlam).2, div_eq_mul_inv, mul_comm]

lemma pointwiseResolvent_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (lam : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ pointwiseResolvent hadm lam f x :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.exp_nonneg _) (pointwiseSemigroup_nonneg hadm t hf_nn x)

lemma pointwiseResolvent_mono (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (hle : ∀ z, f z ≤ g z) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam f x ≤ pointwiseResolvent hadm lam g x := by
  refine setIntegral_mono_on
    (integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hMf hf_bdd x)
    (integrableOn_exp_pointwiseSemigroup hadm hlam hg_meas hMg hg_bdd x)
    measurableSet_Ioi fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (pointwiseSemigroup_mono hadm ht hf_meas hf_bdd hg_meas hg_bdd hle x)
    (Real.exp_nonneg _)

lemma pointwiseResolvent_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam (fun z ↦ f z + g z) x =
      pointwiseResolvent hadm lam f x + pointwiseResolvent hadm lam g x := by
  dsimp only [pointwiseResolvent]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * pointwiseSemigroup hadm t (fun z ↦ f z + g z) x =
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x +
          Real.exp (-(lam * t)) * pointwiseSemigroup hadm t g x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [pointwiseSemigroup_add hadm ht hf_meas hf_bdd hg_meas hg_bdd x, mul_add]
  rw [hcongr]
  exact integral_add (integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hMf hf_bdd x)
    (integrableOn_exp_pointwiseSemigroup hadm hlam hg_meas hMg hg_bdd x)

lemma pointwiseResolvent_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam (fun z ↦ f z - g z) x =
      pointwiseResolvent hadm lam f x - pointwiseResolvent hadm lam g x := by
  dsimp only [pointwiseResolvent]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * pointwiseSemigroup hadm t (fun z ↦ f z - g z) x =
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x -
          Real.exp (-(lam * t)) * pointwiseSemigroup hadm t g x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [pointwiseSemigroup_sub hadm ht hf_meas hf_bdd hg_meas hg_bdd x, mul_sub]
  rw [hcongr]
  exact integral_sub (integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hMf hf_bdd x)
    (integrableOn_exp_pointwiseSemigroup hadm hlam hg_meas hMg hg_bdd x)

lemma pointwiseResolvent_const_mul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (lam c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam (fun z ↦ c * f z) x =
      c * pointwiseResolvent hadm lam f x := by
  dsimp only [pointwiseResolvent]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pointwiseSemigroup_const_mul]; ring

private lemma setIntegral_Ioi_add_right (g : ℝ → ℝ) (t : ℝ) :
    ∫ u in Ioi (0 : ℝ), g (u + t) = ∫ s in Ioi t, g s := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (measurableEmbedding_addRight t) g (Ioi t)
  have hpre : (fun u : ℝ ↦ u + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by
    ext u; simp [mem_Ioi]
  rw [hpre] at hmp
  exact hmp

lemma pointwiseSemigroup_semigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (_hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseSemigroup hadm s (pointwiseSemigroup hadm t f) x =
      pointwiseSemigroup hadm (s + t) f x := by
  have hp_joint : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm s x q.1 * (pCan hadm t q.1 q.2 * f q.2)) :=
    ((measurable_pCan hadm).comp ((measurable_const (a := s)).prodMk
      ((measurable_const (a := x)).prodMk measurable_fst))).mul
      (((measurable_pCan hadm).comp ((measurable_const (a := t)).prodMk
        (measurable_fst.prodMk measurable_snd))).mul (hf_meas.comp measurable_snd))
  have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm s x q.1 * (pCan hadm t q.1 q.2 * f q.2)) (volume.prod volume) := by
    rw [integrable_prod_iff hp_joint.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦
      (pCan_mul_integrable hadm ht z hf_meas hf_bdd).const_mul (pCan hadm s x z), ?_⟩
    have hbd : ∀ z, ∫ w, ‖pCan hadm s x z * (pCan hadm t z w * f w)‖ ≤
        pCan hadm s x z * M := fun z ↦ by
      have h1 : Integrable (fun w ↦ ‖pCan hadm s x z * (pCan hadm t z w * f w)‖) volume :=
        ((pCan_mul_integrable hadm ht z hf_meas hf_bdd).const_mul (pCan hadm s x z)).norm
      refine (integral_mono h1 ((pCan_integrable hadm ht z).const_mul (pCan hadm s x z * M))
        fun w ↦ ?_).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (pCan_nonneg hadm s x z), abs_of_nonneg (pCan_nonneg hadm t z w)]
        calc pCan hadm s x z * (pCan hadm t z w * |f w|)
            ≤ pCan hadm s x z * (pCan hadm t z w * M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_bdd w)
                (pCan_nonneg hadm t z w)) (pCan_nonneg hadm s x z)
          _ = pCan hadm s x z * M * pCan hadm t z w := by ring
      · rw [integral_const_mul, integral_pCan_eq_one hadm ht z, mul_one]
    have hm_outer : Measurable (fun z ↦ ∫ w, ‖pCan hadm s x z * (pCan hadm t z w * f w)‖) :=
      hp_joint.norm.stronglyMeasurable.integral_prod_right'.measurable
    refine ((pCan_integrable hadm hs x).mul_const M).mono' hm_outer.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hbd z
  calc pointwiseSemigroup hadm s (pointwiseSemigroup hadm t f) x
      = ∫ z, ∫ w, pCan hadm s x z * (pCan hadm t z w * f w) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [pointwiseSemigroup]
          rw [← integral_const_mul]
    _ = ∫ w, ∫ z, pCan hadm s x z * (pCan hadm t z w * f w) :=
          integral_integral_swap hint_prod
    _ = ∫ w, pCan hadm (s + t) x w * f w := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          have hrew : (fun z ↦ pCan hadm s x z * (pCan hadm t z w * f w)) =
              fun z ↦ (pCan hadm s x z * pCan hadm t z w) * f w :=
            funext fun z ↦ by ring
          rw [hrew, integral_mul_const, pCan_chapman hadm hs ht x w]
    _ = pointwiseSemigroup hadm (s + t) f x := rfl

lemma pointwiseResolvent_remainder (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam f x =
      (∫ s in Ioc (0 : ℝ) t, Real.exp (-(lam * s)) * pointwiseSemigroup hadm s f x) +
        Real.exp (-(lam * t)) * pointwiseSemigroup hadm t (pointwiseResolvent hadm lam f) x := by
  have hint_all := integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hM hf_bdd x
  have hunion : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht.le).symm
  have hsplit : pointwiseResolvent hadm lam f x =
      (∫ s in Ioc (0 : ℝ) t, Real.exp (-(lam * s)) * pointwiseSemigroup hadm s f x) +
        ∫ s in Ioi t, Real.exp (-(lam * s)) * pointwiseSemigroup hadm s f x := by
    dsimp only [pointwiseResolvent]
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self)
      (hint_all.mono_set (Ioi_subset_Ioi ht.le))]
  rw [hsplit]
  congr 1
  have hshift : ∫ s in Ioi t, Real.exp (-(lam * s)) * pointwiseSemigroup hadm s f x =
      ∫ u in Ioi (0 : ℝ),
        Real.exp (-(lam * (u + t))) * pointwiseSemigroup hadm (u + t) f x :=
    (setIntegral_Ioi_add_right (fun s : ℝ ↦
      Real.exp (-(lam * s)) * pointwiseSemigroup hadm s f x) t).symm
  rw [hshift]
  have hprod_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(lam * q.1)) * (pCan hadm t x q.2 * pointwiseSemigroup hadm q.1 f q.2))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(lam * q.1)) * (pCan hadm t x q.2 * pointwiseSemigroup hadm q.1 f q.2)) :=
      ((measurable_const.mul measurable_fst).neg.exp).mul
        (((measurable_pCan hadm).comp ((measurable_const (a := t)).prodMk
          ((measurable_const (a := x)).prodMk measurable_snd))).mul
          (measurable_pointwiseSemigroup hadm hf_meas))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact ((pCan_mul_integrable hadm ht x
        ((measurable_pointwiseSemigroup hadm hf_meas).comp (measurable_const.prodMk measurable_id))
        (fun z ↦ abs_pointwiseSemigroup_le hadm hu z hf_meas hM hf_bdd)).const_mul _)
    · have hbd : ∀ u ∈ Ioi (0 : ℝ),
          ∫ z, ‖Real.exp (-(lam * u)) * (pCan hadm t x z * pointwiseSemigroup hadm u f z)‖ ≤
            Real.exp (-(lam * u)) * M := fun u hu ↦ by
        have h1 : Integrable (fun z ↦
            ‖Real.exp (-(lam * u)) * (pCan hadm t x z * pointwiseSemigroup hadm u f z)‖)
            volume :=
          ((pCan_mul_integrable hadm ht x
            ((measurable_pointwiseSemigroup hadm hf_meas).comp
              (measurable_const.prodMk measurable_id))
            (fun z ↦ abs_pointwiseSemigroup_le hadm hu z hf_meas hM hf_bdd)).const_mul _).norm
        refine (integral_mono h1 ((pCan_integrable hadm ht x).const_mul (Real.exp (-(lam * u)) * M))
          fun z ↦ ?_).trans_eq ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (pCan_nonneg hadm t x z)]
          calc Real.exp (-(lam * u)) * (pCan hadm t x z * |pointwiseSemigroup hadm u f z|)
              ≤ Real.exp (-(lam * u)) * (pCan hadm t x z * M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (abs_pointwiseSemigroup_le hadm hu z hf_meas hM hf_bdd)
                  (pCan_nonneg hadm t x z)) (Real.exp_pos _).le
            _ = Real.exp (-(lam * u)) * M * pCan hadm t x z := by ring
        · rw [integral_const_mul, integral_pCan_eq_one hadm ht x, mul_one]
      have hm_out : Measurable (fun u : ℝ ↦
          ∫ z, ‖Real.exp (-(lam * u)) * (pCan hadm t x z * pointwiseSemigroup hadm u f z)‖) :=
        hm.norm.stronglyMeasurable.integral_prod_right'.measurable
      refine ((integrableOn_exp_Ioi_val hlam).1.mul_const M).mono'
        hm_out.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hbd u hu
  calc ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * (u + t))) * pointwiseSemigroup hadm (u + t) f x
      = Real.exp (-(lam * t)) * ∫ u in Ioi (0 : ℝ),
          Real.exp (-(lam * u)) * pointwiseSemigroup hadm (t + u) f x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [add_comm t u, mul_add, neg_add, Real.exp_add]; ring
    _ = Real.exp (-(lam * t)) * ∫ u in Ioi (0 : ℝ),
          ∫ z, Real.exp (-(lam * u)) * (pCan hadm t x z * pointwiseSemigroup hadm u f z) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          rw [← pointwiseSemigroup_semigroup hadm ht hu hf_meas hM hf_bdd x]
          dsimp only [pointwiseSemigroup]
          rw [← integral_const_mul]
    _ = Real.exp (-(lam * t)) * ∫ z, ∫ u in Ioi (0 : ℝ),
          Real.exp (-(lam * u)) * (pCan hadm t x z * pointwiseSemigroup hadm u f z) := by
          congr 1
          exact integral_integral_swap hprod_int
    _ = Real.exp (-(lam * t)) * pointwiseSemigroup hadm t (pointwiseResolvent hadm lam f) x := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have hrew : (fun u : ℝ ↦ Real.exp (-(lam * u)) *
                (pCan hadm t x z * pointwiseSemigroup hadm u f z)) =
              fun u ↦ pCan hadm t x z * (Real.exp (-(lam * u)) * pointwiseSemigroup hadm u f z) :=
            funext fun u ↦ by ring
          rw [hrew, integral_const_mul]
          rfl

lemma pointwiseResolvent_sub_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam f x - pointwiseResolvent hadm (lam + c) f x =
      c * pointwiseResolvent hadm (lam + c) (pointwiseResolvent hadm lam f) x := by
  have hlc : 0 < lam + c := by linarith
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-((lam + c) * q.1)) * (Real.exp (-(lam * q.2)) *
        pointwiseSemigroup hadm (q.1 + q.2) f x))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable (fun q : ℝ × ℝ ↦ Real.exp (-((lam + c) * q.1)) *
        (Real.exp (-(lam * q.2)) * pointwiseSemigroup hadm (q.1 + q.2) f x)) :=
      ((measurable_const.mul measurable_fst).neg.exp).mul
        (((measurable_const.mul measurable_snd).neg.exp).mul
          ((measurable_pointwiseSemigroup hadm hf_meas).comp
            ((measurable_fst.add measurable_snd).prodMk measurable_const)))
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        (Real.exp (-((lam + c) * q.1)) * M) * Real.exp (-(lam * q.2)))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      ((integrableOn_exp_Ioi_val hlc).1.mul_const M).mul_prod (integrableOn_exp_Ioi_val hlam).1
    refine hdom.mono' hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have hq_pos : 0 < q.1 + q.2 := add_pos hq.1 hq.2
    have hP := abs_pointwiseSemigroup_le hadm hq_pos x hf_meas hM hf_bdd
    calc Real.exp (-((lam + c) * q.1)) * (Real.exp (-(lam * q.2)) *
          |pointwiseSemigroup hadm (q.1 + q.2) f x|)
        ≤ Real.exp (-((lam + c) * q.1)) * (Real.exp (-(lam * q.2)) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (Real.exp (-((lam + c) * q.1)) * M) * Real.exp (-(lam * q.2)) := by ring
  have hrhs_eq : c * pointwiseResolvent hadm (lam + c) (pointwiseResolvent hadm lam f) x =
      c * ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        Real.exp (-((lam + c) * q.1)) * (Real.exp (-(lam * q.2)) *
          pointwiseSemigroup hadm (q.1 + q.2) f x) := by
    congr 1
    dsimp only [pointwiseResolvent]
    symm
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod_int]
    symm
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only
    rw [integral_const_mul]
    congr 1
    have hprod_z : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        pCan hadm s x q.1 * (Real.exp (-(lam * q.2)) * pointwiseSemigroup hadm q.2 f q.1))
        (volume.prod (volume.restrict (Ioi 0))) := by
      have hmz : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          pCan hadm s x q.1 * (Real.exp (-(lam * q.2)) * pointwiseSemigroup hadm q.2 f q.1)) :=
        ((measurable_pCan hadm).comp ((measurable_const (a := s)).prodMk
          ((measurable_const (a := x)).prodMk measurable_fst))).mul
          (((measurable_const.mul measurable_snd).neg.exp).mul
            ((measurable_pointwiseSemigroup hadm hf_meas).comp
              (measurable_snd.prodMk measurable_fst)))
      have hdomz : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (pCan hadm s x q.1 * M) * Real.exp (-(lam * q.2)))
          (volume.prod (volume.restrict (Ioi 0))) :=
        ((pCan_integrable hadm hs x).mul_const M).mul_prod (integrableOn_exp_Ioi_val hlam).1
      refine hdomz.mono' hmz.aestronglyMeasurable ?_
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pCan_nonneg hadm s x q.1),
        abs_of_pos (Real.exp_pos _)]
      calc pCan hadm s x q.1 * (Real.exp (-(lam * q.2)) *
            |pointwiseSemigroup hadm q.2 f q.1|)
          ≤ pCan hadm s x q.1 * (Real.exp (-(lam * q.2)) * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (abs_pointwiseSemigroup_le hadm hq.2 q.1 hf_meas hM hf_bdd)
              (Real.exp_pos _).le) (pCan_nonneg hadm s x q.1)
        _ = (pCan hadm s x q.1 * M) * Real.exp (-(lam * q.2)) := by ring
    calc pointwiseSemigroup hadm s (pointwiseResolvent hadm lam f) x
        = ∫ z, ∫ u in Ioi (0 : ℝ), pCan hadm s x z *
            (Real.exp (-(lam * u)) * pointwiseSemigroup hadm u f z) := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only [pointwiseResolvent]
            rw [← integral_const_mul]
      _ = ∫ u in Ioi (0 : ℝ), ∫ z, pCan hadm s x z *
            (Real.exp (-(lam * u)) * pointwiseSemigroup hadm u f z) :=
            integral_integral_swap hprod_z
      _ = ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) *
            pointwiseSemigroup hadm (s + u) f x := by
            refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
            have hrew : (fun z ↦ pCan hadm s x z *
                  (Real.exp (-(lam * u)) * pointwiseSemigroup hadm u f z)) =
                fun z ↦ Real.exp (-(lam * u)) * (pCan hadm s x z *
                  pointwiseSemigroup hadm u f z) := funext fun z ↦ by ring
            rw [hrew, integral_const_mul,
              ← pointwiseSemigroup_semigroup hadm hs hu hf_meas hM hf_bdd x]
            rfl
  have hshear : ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        Real.exp (-((lam + c) * q.1)) * (Real.exp (-(lam * q.2)) *
          pointwiseSemigroup hadm (q.1 + q.2) f x) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-(c * s)) *
        ∫ t in Ioi s, Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hshift : ∫ u in Ioi (0 : ℝ), Real.exp (-((lam + c) * s)) *
          (Real.exp (-(lam * u)) * pointwiseSemigroup hadm (s + u) f x) =
        Real.exp (-(c * s)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * (u + s))) *
            pointwiseSemigroup hadm (u + s) f x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show -((lam + c) * s) = -(c * s) + -(lam * s) by ring, Real.exp_add,
        add_comm u s, mul_add (lam : ℝ) s u, neg_add, Real.exp_add]
      ring
    rw [hshift, setIntegral_Ioi_add_right (fun t : ℝ ↦
      Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) s]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [add_zero]
  have hswap2 : Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-(c * q.1)) * (Real.exp (-(lam * q.2)) * pointwiseSemigroup hadm q.2 f x))
      (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).restrict
        {q : ℝ × ℝ | q.1 < q.2}) := by
    have hm : Measurable (fun q : ℝ × ℝ ↦
        Real.exp (-(c * q.1)) * (Real.exp (-(lam * q.2)) * pointwiseSemigroup hadm q.2 f x)) :=
      ((measurable_const.mul measurable_fst).neg.exp).mul
        (((measurable_const.mul measurable_snd).neg.exp).mul
          ((measurable_pointwiseSemigroup hadm hf_meas).comp
            (measurable_snd.prodMk measurable_const)))
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        Real.exp (-(c * q.1)) * (Real.exp (-(lam * q.2)) * M))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      (integrableOn_exp_Ioi_val hc_pos).1.mul_prod ((integrableOn_exp_Ioi_val hlam).1.mul_const M)
    refine (hdom.mono_measure Measure.restrict_le_self).mono' hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict,
      Measure.restrict_restrict (measurableSet_lt measurable_fst measurable_snd)]
    filter_upwards [ae_restrict_mem ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_Ioi.prod measurableSet_Ioi))] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have hq2_pos : 0 < q.2 := hq.2.2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_pointwiseSemigroup_le hadm hq2_pos x hf_meas hM hf_bdd) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have h2d : c * ∫ s in Ioi (0 : ℝ), Real.exp (-(c * s)) *
        ∫ t in Ioi s, Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x =
      pointwiseResolvent hadm lam f x - pointwiseResolvent hadm (lam + c) f x := by
    have hdom_full : Integrable (fun q : ℝ × ℝ ↦
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
          Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
            pointwiseSemigroup hadm p.2 f x)) q)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      (integrable_indicator_iff (measurableSet_lt measurable_fst measurable_snd)).mpr hswap2
    have hLHS : ∫ s in Ioi (0 : ℝ), Real.exp (-(c * s)) *
          ∫ t in Ioi s, Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x =
        ∫ q : ℝ × ℝ, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
          Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
            pointwiseSemigroup hadm p.2 f x)) q
          ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [integral_prod _ hdom_full]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hcongr : ∫ t in Ioi (0 : ℝ),
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
              Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
                pointwiseSemigroup hadm p.2 f x)) (s, t) =
          ∫ t in Ioi s, Real.exp (-(c * s)) *
            (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) := by
        have heq_ind : ∀ t, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
              Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
                pointwiseSemigroup hadm p.2 f x)) (s, t) =
            (Ioi s).indicator (fun t ↦ Real.exp (-(c * s)) *
              (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x)) t := by
          intro t; by_cases h : s < t <;> simp [h]
        simp_rw [heq_ind]
        rw [setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.mpr (Ioi_subset_Ioi hs.out.le)]
      rw [hcongr, integral_const_mul]
    have hRHS : ∫ q : ℝ × ℝ, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
          Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
            pointwiseSemigroup hadm p.2 f x)) q
          ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
        ∫ t in Ioi (0 : ℝ), (∫ s in Ioo (0 : ℝ) t, Real.exp (-(c * s))) *
          (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) := by
      rw [integral_prod_symm _ hdom_full]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ht ↦ ?_
      have hinter : ∫ s in Ioi (0 : ℝ),
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
              Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
                pointwiseSemigroup hadm p.2 f x)) (s, t) =
          ∫ s in Ioo (0 : ℝ) t, Real.exp (-(c * s)) *
            (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) := by
        have heq_ind2 : ∀ s, s ∈ Ioi (0 : ℝ) →
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
              Real.exp (-(c * p.1)) * (Real.exp (-(lam * p.2)) *
                pointwiseSemigroup hadm p.2 f x)) (s, t) =
            (Iio t).indicator (fun s ↦ Real.exp (-(c * s)) *
              (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x)) s := by
          intro s _
          by_cases h : s < t <;> simp [h]
        rw [setIntegral_congr_fun measurableSet_Ioi heq_ind2,
          setIntegral_indicator measurableSet_Iio]
        have hinter_set : Ioi (0 : ℝ) ∩ Iio t = Ioo (0 : ℝ) t := by
          ext s; simp
        rw [hinter_set]
      rw [hinter, integral_mul_const]
    rw [hLHS, hRHS, ← integral_const_mul]
    have hcalc : ∀ t ∈ Ioi (0 : ℝ),
        c * ((∫ s in Ioo (0 : ℝ) t, Real.exp (-(c * s))) *
          (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x)) =
        Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x -
          Real.exp (-((lam + c) * t)) * pointwiseSemigroup hadm t f x := fun t ht ↦ by
      have hint_Ioo : ∫ s in Ioo (0 : ℝ) t, Real.exp (-(c * s)) =
          (1 - Real.exp (-(c * t))) / c := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.out.le]
        have hd : ∀ s ∈ Set.uIcc 0 t,
            HasDerivAt (fun r : ℝ ↦ -(Real.exp (-(c * r)) / c)) (Real.exp (-(c * s))) s :=
          fun s _ ↦ by
            have h1 := ((hasDerivAt_id s).const_mul c).neg.exp
            have h2 := (h1.div_const c).neg
            refine h2.congr_deriv ?_
            simp only [Pi.neg_apply, id_eq, mul_one]
            field_simp [hc_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable
            0 t)]
        simp only [mul_zero, neg_zero, Real.exp_zero]
        ring
      have hcancel : c * ((∫ s in Ioo (0 : ℝ) t, Real.exp (-(c * s))) *
            (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x)) =
          (1 - Real.exp (-(c * t))) * (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) := by
        rw [hint_Ioo]; field_simp [hc_pos.ne']
      have hexp : Real.exp (-(c * t)) * Real.exp (-(lam * t)) =
          Real.exp (-((lam + c) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc c * ((∫ s in Ioo (0 : ℝ) t, Real.exp (-(c * s))) *
              (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x))
          = (1 - Real.exp (-(c * t))) *
              (Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x) := hcancel
        _ = Real.exp (-(lam * t)) * pointwiseSemigroup hadm t f x -
              (Real.exp (-(c * t)) * Real.exp (-(lam * t))) *
                pointwiseSemigroup hadm t f x := by ring
        _ = _ := by rw [hexp]
    rw [setIntegral_congr_fun measurableSet_Ioi hcalc]
    exact (integral_sub
      (integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hM hf_bdd x)
      (integrableOn_exp_pointwiseSemigroup hadm hlc hf_meas hM hf_bdd x))
  rw [hrhs_eq, hshear, h2d]

end PointwiseResolvent

/-! ### 2. Green Resolvent Kernel Representation and $\lambda \to 0^+$ Limit -/

section GreenPotentialBridge

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma pointwiseResolvent_eq_integral_greenResolventKernel
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {lam R : ℝ} (hlam : 0 < lam) (_hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (_hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_supp : ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f z = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam f x =
      ∫ z, greenResolventKernel hadm lam x z * f z := by
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(lam * q.1)) * (pCan hadm q.1 x q.2 * f q.2)) :=
    ((measurable_const.mul measurable_fst).neg.exp).mul
      (((measurable_pCan hadm).comp (measurable_fst.prodMk
        ((measurable_const (a := x)).prodMk measurable_snd))).mul
        (hf_meas.comp measurable_snd))
  have hint_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(lam * q.1)) * (pCan hadm q.1 x q.2 * f q.2))
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hm_enorm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ‖Real.exp (-(lam * q.1)) * (pCan hadm q.1 x q.2 * f q.2)‖) :=
      (hm.norm).ennreal_ofReal
    have hswap := lintegral_prod_symm
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ‖Real.exp (-(lam * q.1)) * (pCan hadm q.1 x q.2 * f q.2)‖)
      hm_enorm.aemeasurable
    simp only [Real.norm_eq_abs] at hswap ⊢
    rw [hswap]
    have hae_ne : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, z ≠ x := by
      rw [ae_iff]
      simpa using volume_singleton_eq_zero hadm x
    have hinner : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |Real.exp (-(lam * t)) *
            (pCan hadm t x z * f z)|) =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (greenResolventKernel hadm lam x z * |f z|) := by
      filter_upwards [hae_ne] with z hne
      have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * pCan hadm t x z)
          (Ioi 0) volume := integrableOn_exp_pCan_Ioi hadm htrans hlam.le hne.symm
      have hcongr : ∀ t : ℝ,
          ENNReal.ofReal |Real.exp (-(lam * t)) * (pCan hadm t x z * f z)| =
            ENNReal.ofReal |f z| * ENNReal.ofReal (Real.exp (-(lam * t)) * pCan hadm t x z) := by
        intro t
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (pCan_nonneg hadm t x z), ← mul_assoc, mul_comm _ |f z|,
          ENNReal.ofReal_mul (abs_nonneg (f z))]
      simp_rw [hcongr]
      have hm_t : Measurable (fun t : ℝ ↦
          ENNReal.ofReal (Real.exp (-(lam * t)) * pCan hadm t x z)) :=
        (((measurable_const.mul measurable_id).neg.exp).mul
          (measurable_pCan_time hadm x z)).ennreal_ofReal
      rw [lintegral_const_mul _ hm_t,
        ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun t ↦
          mul_nonneg (Real.exp_nonneg _) (pCan_nonneg hadm t x z)),
        ← ENNReal.ofReal_mul (abs_nonneg (f z)), mul_comm |f z|]
      rfl
    have hdom_ball : ∫⁻ z, ENNReal.ofReal (greenResolventKernel hadm lam x z * |f z|) ≤
        ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ENNReal.ofReal (greenFunction (pCan hadm) x z * M) := by
      have hsub_ind :
          (fun z ↦ ENNReal.ofReal (greenResolventKernel hadm lam x z * |f z|)) ≤ᵐ[volume]
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
              (fun z ↦ ENNReal.ofReal (greenFunction (pCan hadm) x z * M)) := by
        filter_upwards [hae_ne] with z hne
        by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · rw [Set.indicator_of_mem hz]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul
            (greenResolventKernel_le_greenFunction hadm htrans hlam.le hne.symm)
            (hf_bdd z) (abs_nonneg _) (greenFunction_pCan_nonneg hadm x z))
        · have hz_ball : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
            fun hm ↦ hz (Metric.ball_subset_closedBall hm)
          rw [Set.indicator_of_notMem hz, hf_supp z hz_ball, abs_zero, mul_zero,
            ENNReal.ofReal_zero]
      calc ∫⁻ z, ENNReal.ofReal (greenResolventKernel hadm lam x z * |f z|)
          ≤ ∫⁻ z, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
              (fun z ↦ ENNReal.ofReal (greenFunction (pCan hadm) x z * M)) z :=
            lintegral_mono_ae hsub_ind
        _ = ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ENNReal.ofReal (greenFunction (pCan hadm) x z * M) :=
            lintegral_indicator measurableSet_closedBall _
    have hlt_top : ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (greenFunction (pCan hadm) x z * M) < ⊤ := by
      have hint_G := (integrableOn_greenFunction_pCan_compact hadm htrans
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) x).mul_const M
      have h_eq := hint_G.lintegral_lt_top
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall fun z _ ↦ le_rfl) h_eq
    calc ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |Real.exp (-(lam * t)) *
            (pCan hadm t x z * f z)|
        = ∫⁻ z, ENNReal.ofReal (greenResolventKernel hadm lam x z * |f z|) :=
          lintegral_congr_ae hinner
      _ ≤ ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal (greenFunction (pCan hadm) x z * M) := hdom_ball
      _ < ⊤ := hlt_top
  calc pointwiseResolvent hadm lam f x
      = ∫ t in Ioi (0 : ℝ), ∫ z, Real.exp (-(lam * t)) * (pCan hadm t x z * f z) := by
          dsimp only [pointwiseResolvent, pointwiseSemigroup]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [← integral_const_mul]
    _ = ∫ z, ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (pCan hadm t x z * f z) :=
          integral_integral_swap hint_prod
    _ = ∫ z, greenResolventKernel hadm lam x z * f z := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have hrew : (fun t : ℝ ↦ Real.exp (-(lam * t)) * (pCan hadm t x z * f z)) =
              fun t ↦ (Real.exp (-(lam * t)) * pCan hadm t x z) * f z :=
            funext fun t ↦ by ring
          rw [hrew, integral_mul_const]
          rfl

lemma tendsto_pointwiseResolvent_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_supp : HasCompactSupport φ)
    (hφ_cont : Continuous φ) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun lam : ℝ ↦ pointwiseResolvent hadm lam φ x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ z, greenFunction (pCan hadm) x z * φ z)) := by
  obtain ⟨R, hR_sub⟩ := hφ_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_ball : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hsupp_zero : ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, φ z = 0 :=
    fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp_ball hm)
  obtain ⟨M, hM_bd⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hM_nn : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM_bd 0)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator
      (fun z ↦ greenFunction (pCan hadm) x z * M)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (integrableOn_greenFunction_pCan_compact hadm htrans
      (isCompact_closedBall 0 R₀) x).mul_const M
  have hae_ne : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, z ≠ x := by
    rw [ae_iff]
    simpa using volume_singleton_eq_zero hadm x
  have hlim : Tendsto (fun lam : ℝ ↦ ∫ z, greenResolventKernel hadm lam x z * φ z)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ z, greenFunction (pCan hadm) x z * φ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun lam ↦ ?_
      have hm : Measurable (fun z ↦ greenResolventKernel hadm lam x z * φ z) := by
        have hmG : Measurable (greenResolventKernel hadm lam x) := by
          have hm0 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
              Real.exp (-(lam * q.2)) * pCan hadm q.2 x q.1) :=
            ((measurable_const.mul measurable_snd).neg.exp).mul
              ((measurable_pCan hadm).comp
                (measurable_snd.prodMk ((measurable_const (a := x)).prodMk measurable_fst)))
          exact (hm0.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
        exact hmG.mul hφ_cont.measurable
      exact hm.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_
      filter_upwards [hae_ne] with z hne
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (greenResolventKernel_nonneg hadm lam x z)]
      by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀
      · dsimp only [bound]
        rw [Set.indicator_of_mem hz]
        exact mul_le_mul (greenResolventKernel_le_greenFunction hadm htrans hlam.out.le hne.symm)
          (hM_bd z) (abs_nonneg _) (greenFunction_pCan_nonneg hadm x z)
      · dsimp only [bound]
        rw [Set.indicator_of_notMem hz,
          hsupp_zero z (fun hm ↦ hz (Metric.ball_subset_closedBall hm)), abs_zero, mul_zero]
    · filter_upwards [hae_ne] with z hne
      exact (tendsto_greenResolventKernel_zero hadm htrans hne.symm).mul_const (φ z)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (pointwiseResolvent_eq_integral_greenResolventKernel hadm htrans hlam.out hR₀_pos
    hφ_cont.measurable hM_nn hM_bd hsupp_zero x).symm

end GreenPotentialBridge

end ProbabilityTheory

