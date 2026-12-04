module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormIdentity
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashBound
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus

/-!
# Ultracontractive Bounds and Energy Domain Bridge for `dirichletSemigroup`

Links the Hilbert-space Dirichlet form space `dirichletFormSpace hadm D` to the maximal nonlocal
Euclidean Dirichlet domain `nonlocalEuclideanDirichletDomain β α ψ κ Set.univ`, and derives uniform
$L^1 \to L^2$, $L^2 \to L^\infty$, and $L^1 \to L^\infty$ ultracontractivity for
`dirichletSemigroup hadm hD` from Nash's inequality (`exists_euclidean_nash_inequality`) and
left-Dini decay (`dini_power_decay_le` when $\beta = 0$, `dini_twoRegime_power_decay_le` when
$\beta \ne 0$).

## Main declarations

* `ProbabilityTheory.dirichletFormSpace_mem_nonlocalDomain`: every $z \in V_D$ lifts to a
  measurable representative in `nonlocalEuclideanDirichletDomain β α ψ κ Set.univ` with exact
  energy identity.
* `ProbabilityTheory.dirichletFormSpace_inner_snd_eq`: exact bilinear identity
  $\langle z_1.\mathrm{snd}, z_2.\mathrm{snd}\rangle_{L^2(\mu_J)} = \frac{1}{2}
  \mathcal{E}_{\mathbb{R}^d}(u_1, u_2)$.
* `ProbabilityTheory.jumpUltraL1L2`: two-regime time decay scale for $L^1 \to L^2$ estimates.
* `ProbabilityTheory.dirichletSemigroup_l1_to_l2_le`: uniform $L^1 \to L^2$ ultracontractivity.
* `ProbabilityTheory.dirichletSemigroup_l2_to_linfty_ae`: uniform pointwise a.e. $L^2 \to L^\infty$.
* `ProbabilityTheory.dirichletSemigroup_l1_to_linfty_ae`: uniform pointwise a.e. $L^1 \to L^\infty$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Exact Energy and Bilinear Form Identification on `dirichletFormSpace` -/

section DomainBridge

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Any measurable function $v$ a.e. equal to a member $u \in \mathcal{F}(\mathbb{R}^d)$ also
belongs to $\mathcal{F}(\mathbb{R}^d)$ with the same Dirichlet form value. -/
lemma mem_nonlocalEuclideanDirichletDomain_of_ae_eq
    (_hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_meas : Measurable v) (huv : v =ᵐ[volume] u) :
    v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have h1 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v q.1) =ᵐ[
      volume.prod volume] fun q ↦ u q.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae huv
  have h2 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v q.2) =ᵐ[
      volume.prod volume] fun q ↦ u q.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae huv
  have hsq_ae : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) =ᵐ[volume.prod volume]
      fun q ↦ (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
    filter_upwards [h1, h2] with q ha hb
    rw [ha, hb]
  have hv_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Set.univ ×ˢ Set.univ) (volume.prod volume) := by
    have hu2 := hu.2
    rw [Set.univ_prod_univ, integrableOn_univ] at hu2 ⊢
    exact hu2.congr hsq_ae.symm
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := ⟨hv_meas, hv_int⟩
  refine ⟨hv_dom, ?_⟩
  rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hv_dom,
    nonlocalEuclideanDirichletForm_self_eq_integral_prod hu]
  exact setIntegral_congr_ae (MeasurableSet.univ.prod MeasurableSet.univ)
    (hsq_ae.mono fun _ h _ ↦ h)

/-- Every $z \in V_D$ yields a measurable $L^2_0(D)$ representative in
`nonlocalEuclideanDirichletDomain β α ψ κ Set.univ` whose ambient nonlocal Dirichlet form equals
$2 \|z.\mathrm{snd}\|_{L^2(\mu_J)}^2$. -/
theorem dirichletFormSpace_mem_nonlocalDomain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (z : ↥(dirichletFormSpace hadm D)) :
    ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
        EuclideanSpace ℝ (Fin d) → ℝ) ∈
        nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
            EuclideanSpace ℝ (Fin d) → ℝ)
          ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
            EuclideanSpace ℝ (Fin d) → ℝ) =
        ‖(WithLp.ofLp z.1).snd‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ :=
    ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
      EuclideanSpace ℝ (Fin d) → ℝ)
  have hu_meas : Measurable u := (Lp.stronglyMeasurable _).measurable
  have hsnd_sq : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((WithLp.ofLp z.1).snd q) ^ 2) (jumpProdMeasure β α ψ κ) :=
    (Lp.memLp (WithLp.ofLp z.1).snd).integrable_sq
  have hae_sub := dirichletFormSpace_snd_ae_eq_sub hadm z.2
  have hu_diff_sq_J : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2) (jumpProdMeasure β α ψ κ) := by
    refine hsnd_sq.congr ?_
    filter_upwards [hae_sub] with q hq
    have hfst : ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) = u := rfl
    rw [hq, hfst]
  have hw_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    measurable_const.mul (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff)
  have hw_nn : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 := fun q ↦
    mul_nonneg (by norm_num)
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
        q.1 q.2)
  have hint_half : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
      (volume.prod volume) := by
    have hsm : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)).toReal •
          (u q.1 - u q.2) ^ 2) (volume.prod volume) :=
      (integrable_withDensity_iff_integrable_smul₀'
        hw_meas.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp
        hu_diff_sq_J
    refine hsm.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn q), smul_eq_mul]
    ring
  have hint_prod : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Set.univ ×ˢ Set.univ) (volume.prod volume) := by
    rw [Set.univ_prod_univ, integrableOn_univ]
    have hmul := hint_half.const_mul (2 : ℝ)
    refine hmul.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only; ring
  have hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := ⟨hu_meas, hint_prod⟩
  refine ⟨hu_dom, ?_⟩
  rw [← (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).2]
  have hint_eq : ∫ q, (u q.1 - u q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) =
      ∫ q, ((WithLp.ofLp z.1).snd q) ^ 2 ∂(jumpProdMeasure β α ψ κ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_sub] with q hq
    have hfst : ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) = u := rfl
    rw [hq, hfst]
  rw [hint_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  simp [sq]

private lemma nonlocalDirichletForm_half_eq_integral_jumpProdMeasure
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : u₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₂ : u₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    ∫ q, (u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2) ∂(jumpProdMeasure β α ψ κ) =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₁ u₂ := by
  have hw_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    measurable_const.mul (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff)
  have hw_nn : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 := fun q ↦
    mul_nonneg (by norm_num)
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
        q.1 q.2)
  rw [jumpProdMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)).toReal •
          ((u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2)) ∂(volume.prod volume) =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * ((u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn q), smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul,
    nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu₁ hu₂,
    Set.univ_prod_univ, setIntegral_univ]

/-- Bilinear energy identity on `dirichletFormSpace`: for all $z_1, z_2 \in V_D$,
$\langle z_1.\mathrm{snd}, z_2.\mathrm{snd} \rangle_{L^2(\mu_J)} =
\frac{1}{2} \mathcal{E}_{\mathbb{R}^d}(\pi_1 z_1, \pi_1 z_2)$. -/
theorem dirichletFormSpace_inner_snd_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (z₁ z₂ : ↥(dirichletFormSpace hadm D)) :
    ⟪(WithLp.ofLp z₁.1).snd, (WithLp.ofLp z₂.1).snd⟫ =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        ((dirichletFormFst hadm D z₁ : ↥(dirichletL2Submodule d D)) :
          EuclideanSpace ℝ (Fin d) → ℝ)
        ((dirichletFormFst hadm D z₂ : ↥(dirichletL2Submodule d D)) :
          EuclideanSpace ℝ (Fin d) → ℝ) := by
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    ((dirichletFormFst hadm D z₁ : ↥(dirichletL2Submodule d D)) :
      EuclideanSpace ℝ (Fin d) → ℝ)
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    ((dirichletFormFst hadm D z₂ : ↥(dirichletL2Submodule d D)) :
      EuclideanSpace ℝ (Fin d) → ℝ)
  have hu₁ := (dirichletFormSpace_mem_nonlocalDomain hadm z₁).1
  have hu₂ := (dirichletFormSpace_mem_nonlocalDomain hadm z₂).1
  rw [L2.inner_def]
  have hint_ae : ∫ q, inner ℝ ((WithLp.ofLp z₁.1).snd q) ((WithLp.ofLp z₂.1).snd q)
        ∂(jumpProdMeasure β α ψ κ) =
      ∫ q, (u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2) ∂(jumpProdMeasure β α ψ κ) := by
    refine integral_congr_ae ?_
    filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm z₁.2,
      dirichletFormSpace_snd_ae_eq_sub hadm z₂.2] with q hq₁ hq₂
    have hfst₁ : ((WithLp.ofLp z₁.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) = u₁ := rfl
    have hfst₂ : ((WithLp.ofLp z₂.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) = u₂ := rfl
    rw [hq₁, hq₂, hfst₁, hfst₂, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]
    rfl
  rw [hint_ae]
  exact nonlocalDirichletForm_half_eq_integral_jumpProdMeasure hadm hu₁ hu₂

/-- Semigroup Dirichlet form identity: for any open $D$ and $z \in V_D$,
`(dirichletSemigroup hadm hD).form (dirichletFormFst hadm D z)` equals
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(\pi_1 z, \pi_1 z)$. -/
theorem dirichletSemigroup_form_eq_nonlocal (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (z : ↥(dirichletFormSpace hadm D)) :
    (dirichletSemigroup hadm hD).form (dirichletFormFst hadm D z) =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
          EuclideanSpace ℝ (Fin d) → ℝ)
        ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
          EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [(dirichletFormFst_mem_formDomain_and_form_eq hadm hD z).2,
    (dirichletFormSpace_mem_nonlocalDomain hadm z).2]

/-- Any $w \in (dirichletSemigroup hadm hD).\mathrm{formDomain}$ yields a measurable $L^2$
representative in `nonlocalEuclideanDirichletDomain β α ψ κ Set.univ` with exact form identity. -/
theorem formDomain_mem_nonlocalDomain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {w : ↥(dirichletL2Submodule d D)}
    (hw : w ∈ (dirichletSemigroup hadm hD).formDomain) :
    (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈
        nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) =
        (dirichletSemigroup hadm hD).form w := by
  obtain ⟨z, hz⟩ := (mem_formDomain_iff_mem_range_dirichletFormFst hadm hD).mp hw
  subst hz
  exact ⟨(dirichletFormSpace_mem_nonlocalDomain hadm z).1,
    (dirichletSemigroup_form_eq_nonlocal hadm hD z).symm⟩

end DomainBridge

/-! ### 2. Abstract Semigroup Norm-Squared Derivative -/

section AbstractNormDeriv

private lemma abstract_op_mem_dom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    {r : ℝ} {u : H} (hu : u ∈ A.domain) :
    T.op r u ∈ A.domain := by
  have huS : u ∈ S.domain := by rw [← S.generator_domain, hgen]; exact hu
  rw [← hgen, S.generator_domain, ← hSop]
  exact S.realOperator_mem_domain huS

private lemma abstract_gen_op_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    {r : ℝ} (u : A.domain) :
    A ⟨T.op r u.1, abstract_op_mem_dom T S hSop A hgen u.2⟩ = T.op r (A u) := by
  have huS : u.1 ∈ S.domain := by rw [← S.generator_domain, hgen]; exact u.2
  have hcomm := S.realOperator_generator_map (s := r) ⟨u.1, huS⟩
  have hL : S.generator ⟨S.realOperator r u.1, by
        rw [S.generator_domain]; exact S.realOperator_mem_domain huS⟩ =
      A ⟨T.op r u.1, abstract_op_mem_dom T S hSop A hgen u.2⟩ := by
    subst hgen; simp_rw [hSop]
  have hR : S.realOperator r (S.generator ⟨u.1, by
        rw [S.generator_domain]; exact huS⟩) = T.op r (A u) := by
    subst hgen; rw [hSop]
  rw [← hL, ← hR, hcomm]

private lemma abstract_hasDerivAt_norm_sq_shifted {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    (_hform_dom : ∀ {u : H}, u ∈ A.domain → u ∈ T.formDomain)
    (hform : ∀ u : A.domain, T.form u.1 = ⟪u.1, -A u⟫)
    (f : H) {a t : ℝ} (_ha : 0 < a) (ht : a < t)
    (hmem_a : T.op a f ∈ A.domain) :
    HasDerivAt (fun r ↦ ‖T.op r f‖ ^ 2) (-2 * T.form (T.op t f)) t := by
  let v : A.domain := ⟨T.op a f, hmem_a⟩
  have hr₀ : 0 < t - a := sub_pos.mpr ht
  have hvS : v.1 ∈ S.domain := by rw [← S.generator_domain, hgen]; exact v.2
  have hS_deriv : HasDerivAt (fun s : ℝ ↦ T.op s v.1) (T.op (t - a) (A v)) (t - a) := by
    have hd := (S.realOperator_hasDerivWithinAt_Ici ⟨v.1, hvS⟩ hr₀.le).hasDerivAt
      (Ici_mem_nhds hr₀)
    have hfn : (fun s : ℝ ↦ S.realOperator s v.1) = (fun s : ℝ ↦ T.op s v.1) := by
      ext s; exact hSop s v.1
    have h1 : S.generator ⟨S.realOperator (t - a) v.1, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hvS⟩ =
        T.op (t - a) (A v) := by
      rw [← abstract_gen_op_comm T S hSop A hgen v]
      subst hgen; simp_rw [hSop]
    rwa [h1, hfn] at hd
  have hshift : HasDerivAt (fun r ↦ T.op (r - a) v.1) (T.op (t - a) (A v)) t := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [one_smul, Function.comp_def] using hS_deriv.scomp t hsub
  have hshift_eq : (fun r ↦ T.op (r - a) v.1) =ᶠ[nhds t] (fun r ↦ T.op r f) := by
    filter_upwards [Ioi_mem_nhds ht] with r (hr : a < r)
    have hr' : 0 ≤ r - a := sub_nonneg.mpr hr.le
    change T.op (r - a) (T.op a f) = T.op r f
    rw [← T.op_add_apply hr' _ha.le, sub_add_cancel]
  have hf_deriv : HasDerivAt (fun r ↦ T.op r f) (T.op (t - a) (A v)) t :=
    hshift.congr_of_eventuallyEq hshift_eq.symm
  have hnorm_deriv := hf_deriv.inner ℝ hf_deriv
  have hre : T.op (t - a) v.1 = T.op t f := by
    change T.op (t - a) (T.op a f) = T.op t f
    rw [← T.op_add_apply hr₀.le _ha.le, sub_add_cancel]
  have hmem_t : T.op t f ∈ A.domain := by
    rw [← hre]
    exact abstract_op_mem_dom T S hSop A hgen v.2
  have hcomm_op : T.op (t - a) (A v) = A ⟨T.op t f, hmem_t⟩ := by
    rw [← abstract_gen_op_comm T S hSop A hgen v]
    congr 1
    exact Subtype.ext hre
  have hform_eq : T.form (T.op t f) = ⟪T.op t f, -T.op (t - a) (A v)⟫ := by
    rw [hcomm_op]
    exact hform ⟨T.op t f, hmem_t⟩
  have hmid : ⟪T.op t f, T.op (t - a) (A v)⟫ + ⟪T.op (t - a) (A v), T.op t f⟫ =
      -2 * T.form (T.op t f) := by
    have hcomm : ⟪T.op (t - a) (A v), T.op t f⟫ = ⟪T.op t f, T.op (t - a) (A v)⟫ :=
      real_inner_comm _ _
    have hinner : ⟪T.op t f, T.op (t - a) (A v)⟫ = -T.form (T.op t f) := by
      rw [hform_eq, inner_neg_right, neg_neg]
    rw [hcomm, hinner]
    ring
  exact (hnorm_deriv.congr_deriv hmid).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (real_inner_self_eq_norm_sq _).symm)

end AbstractNormDeriv

/-! ### 3. Two-Regime Ultracontractive Bounds for `dirichletSemigroup` -/

section Ultracontractivity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Time decay factor for $L^1 \to L^2$ ultracontractivity: equals $t^{-d/(2\alpha)}$ when
$\beta = 0$, and $\max(t^{-d/(2\alpha)}, t^{-d/4})$ when $\beta \ne 0$. -/
noncomputable def jumpUltraL1L2 (β : ℝ≥0∞) (α : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  if β = 0 then t ^ (-(d : ℝ) / (2 * α))
  else max (t ^ (-(d : ℝ) / (2 * α))) (t ^ (-(d : ℝ) / 4))

/-- Time decay factor for $L^1 \to L^\infty$ ultracontractivity: equals $t^{-d/\alpha}$ when
$\beta = 0$, and $\max(t^{-d/\alpha}, t^{-d/2})$ when $\beta \ne 0$. -/
noncomputable def jumpUltraL1LInfty (β : ℝ≥0∞) (α : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  if β = 0 then t ^ (-(d : ℝ) / α)
  else max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2))

lemma jumpUltraL1L2_nonneg (β : ℝ≥0∞) (α : ℝ) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ jumpUltraL1L2 β α d t := by
  unfold jumpUltraL1L2
  split_ifs
  · exact Real.rpow_nonneg ht _
  · exact le_max_of_le_left (Real.rpow_nonneg ht _)

lemma jumpUltraL1L2_pos (β : ℝ≥0∞) (α : ℝ) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < jumpUltraL1L2 β α d t := by
  unfold jumpUltraL1L2
  split_ifs
  · exact Real.rpow_pos_of_pos ht _
  · exact lt_max_of_lt_left (Real.rpow_pos_of_pos ht _)

lemma jumpUltraL1LInfty_nonneg (β : ℝ≥0∞) (α : ℝ) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ jumpUltraL1LInfty β α d t := by
  unfold jumpUltraL1LInfty
  split_ifs
  · exact Real.rpow_nonneg ht _
  · exact le_max_of_le_left (Real.rpow_nonneg ht _)

lemma jumpUltraL1L2_sq_eq (β : ℝ≥0∞) (α : ℝ) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (jumpUltraL1L2 β α d t) ^ 2 = jumpUltraL1LInfty β α d t := by
  have h1 : (t ^ (-(d : ℝ) / (2 * α))) ^ 2 = t ^ (-(d : ℝ) / α) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
    congr 1; push_cast
    by_cases hα : α = 0
    · simp [hα]
    · field_simp [hα]
  have h2 : (t ^ (-(d : ℝ) / 4)) ^ 2 = t ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
    congr 1; push_cast; ring
  unfold jumpUltraL1L2 jumpUltraL1LInfty
  split_ifs with hβ
  · exact h1
  · by_cases hle : t ^ (-(d : ℝ) / (2 * α)) ≤ t ^ (-(d : ℝ) / 4)
    · have hsq : (t ^ (-(d : ℝ) / (2 * α))) ^ 2 ≤ (t ^ (-(d : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hle 2
      rw [h1, h2] at hsq
      rw [max_eq_right hle, max_eq_right hsq, h2]
    · push Not at hle
      have hsq : (t ^ (-(d : ℝ) / 4)) ^ 2 ≤ (t ^ (-(d : ℝ) / (2 * α))) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hle.le 2
      rw [h1, h2] at hsq
      rw [max_eq_left hle.le, max_eq_left hsq, h1]

lemma jumpUltraL1L2_eq_of_le_one (β : ℝ≥0∞) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (d : ℕ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    jumpUltraL1L2 β α d t = t ^ (-(d : ℝ) / (2 * α)) := by
  unfold jumpUltraL1L2
  split_ifs
  · rfl
  · refine max_eq_left ?_
    refine Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ ?_
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hd (by linarith) (by linarith)

lemma jumpUltraL1LInfty_eq_of_le_one (β : ℝ≥0∞) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (d : ℕ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    jumpUltraL1LInfty β α d t = t ^ (-(d : ℝ) / α) := by
  unfold jumpUltraL1LInfty
  split_ifs
  · rfl
  · refine max_eq_left ?_
    refine Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ ?_
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hd hα₀ hα₂.le

lemma jumpUltraL1LInfty_eq_of_one_le (β : ℝ≥0∞) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (d : ℕ) {t : ℝ} (ht₁ : 1 ≤ t) :
    jumpUltraL1LInfty β α d t = t ^ (-(d : ℝ) / (if β = 0 then α else 2)) := by
  unfold jumpUltraL1LInfty
  by_cases hβ : β = 0
  · simp [hβ]
  · simp only [hβ, ↓reduceIte]
    refine max_eq_right ?_
    refine Real.rpow_le_rpow_of_exponent_le ht₁ ?_
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hd hα₀ hα₂.le

lemma jumpUltraL1L2_half_le (β : ℝ≥0∞) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (d : ℕ)
    {t : ℝ} (ht : 0 < t) :
    jumpUltraL1L2 β α d (t / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / (2 * α)) * jumpUltraL1L2 β α d t := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdiv2 : ∀ e : ℝ, 0 ≤ e → (t / 2) ^ (-e) = (2 : ℝ) ^ e * t ^ (-e) := fun e _ ↦ by
    rw [div_eq_mul_inv, Real.mul_rpow ht.le (inv_nonneg.mpr zero_le_two),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
  have h1 : (t / 2) ^ (-(d : ℝ) / (2 * α)) =
      (2 : ℝ) ^ ((d : ℝ) / (2 * α)) * t ^ (-(d : ℝ) / (2 * α)) := by
    rw [neg_div, hdiv2 ((d : ℝ) / (2 * α)) (by positivity)]
  have h2 : (t / 2) ^ (-(d : ℝ) / 4) =
      (2 : ℝ) ^ ((d : ℝ) / 4) * t ^ (-(d : ℝ) / 4) := by
    rw [neg_div, hdiv2 ((d : ℝ) / 4) (by positivity)]
  unfold jumpUltraL1L2
  split_ifs
  · rw [h1]
  · have hpow : (2 : ℝ) ^ ((d : ℝ) / 4) ≤ (2 : ℝ) ^ ((d : ℝ) / (2 * α)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_div_of_nonneg_left hd (by positivity) (by linarith))
    rw [h1, h2]
    exact max_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      ((mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht.le _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

private lemma dirichletSemigroup_form_eq_inner_neg_generator
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (u : (dirichletGenerator hadm hD).domain) :
    (dirichletSemigroup hadm hD).form u.1 = ⟪u.1, -dirichletGenerator hadm hD u⟫ := by
  obtain ⟨f, hf⟩ := u.2
  let z := dirichletFormResolventOne hadm D f
  have hfz : dirichletFormFst hadm D z = u.1 := hf
  have hinner := inner_dirichletFormResolventOne hadm D f z
  change ⟪z.1, z.1⟫ = ⟪f, dirichletFormFst hadm D z⟫ at hinner
  rw [WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hfz] at hinner
  have hform := (dirichletFormFst_mem_formDomain_and_form_eq hadm hD z).2
  rw [hfz] at hform
  have hnorm_eq : ‖(WithLp.ofLp z.1).fst‖ ^ 2 = ⟪u.1, u.1⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪dirichletFormFst hadm D z, dirichletFormFst hadm D z⟫ = ⟪u.1, u.1⟫
    rw [hfz]
  have hsub : (⟨u.1, ⟨f, hf⟩⟩ : (dirichletGenerator hadm hD).domain) =
      ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  have hAu : dirichletGenerator hadm hD u = u.1 - f := by
    change dirichletGenerator hadm hD ⟨u.1, ⟨f, hf⟩⟩ = u.1 - f
    rw [hsub, dirichletGenerator_apply_resolventOne]
    exact congrArg (· - f) hf
  have hcomm : ⟪f, u.1⟫ = ⟪u.1, f⟫ := real_inner_comm _ _
  rw [hAu, neg_sub, inner_sub_right, ← hnorm_eq, ← hcomm, ← hinner, hform]
  ring

private lemma dirichletSemigroup_hasDerivAt_norm_sq
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (f : ↥(dirichletL2Submodule d D)) {a t : ℝ} (ha : 0 < a) (ht : a < t) :
    HasDerivAt (fun r ↦ ‖(dirichletSemigroup hadm hD).op r f‖ ^ 2)
      (-2 * (dirichletSemigroup hadm hD).form ((dirichletSemigroup hadm hD).op t f)) t := by
  obtain ⟨hmem_a, _⟩ := dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm hD ha f
  exact abstract_hasDerivAt_norm_sq_shifted (dirichletSemigroup hadm hD)
    (dirichletContractionSemigroup hadm hD) (fun _ _ ↦ rfl)
    (dirichletGenerator hadm hD) (dirichletGenerator_eq_generator hadm hD)
    (fun {u} hu ↦ by
      obtain ⟨q, hq⟩ := hu
      rw [← hq, ContinuousLinearMap.coe_coe, dirichletL2ResolventOne_apply]
      exact (mem_formDomain_iff_mem_range_dirichletFormFst hadm hD).mpr
        ⟨dirichletFormResolventOne hadm D q, rfl⟩)
    (dirichletSemigroup_form_eq_inner_neg_generator hadm hD) f ha ht hmem_a

private lemma stableLikeScale_zero_eq (α R : ℝ) (hR : 0 < R) :
    stableLikeScale 0 α R = R ^ α := by
  rw [stableLikeScale_def, stableLikeAsymptoticScale_def]
  simp [not_le.mpr hR]

private lemma stableLikeScale_le_max (β : ℝ≥0∞) (α R : ℝ) (hR : 0 < R) :
    stableLikeScale β α R ≤ max (R ^ α) (R ^ (2 : ℝ)) := by
  rw [stableLikeScale_def, stableLikeAsymptoticScale_def]
  simp only [not_le.mpr hR, ↓reduceIte]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma nash_real_step (β : ℝ≥0∞) {g_s E C_N θ₁ θ₂ A_nash : ℝ}
    (hgs : 0 < g_s) (hC_N : 0 < C_N) (_hE : 0 ≤ E) (hA_nash : 0 < A_nash)
    (hA1 : A_nash ≤ (2 * C_N) ^ (-(1 + θ₁))) (hA2 : A_nash ≤ (2 * C_N) ^ (-(1 + θ₂)))
    (hNash1 : g_s ≤ C_N * ((if β = 0 then (g_s / (2 * C_N)) ^ (-θ₁)
        else max ((g_s / (2 * C_N)) ^ (-θ₁)) ((g_s / (2 * C_N)) ^ (-θ₂))) * E +
        g_s / (2 * C_N))) :
    (if β = 0 then A_nash * g_s ^ (1 + θ₁)
     else A_nash * min (g_s ^ (1 + θ₁)) (g_s ^ (1 + θ₂))) ≤ E := by
  let x : ℝ := g_s / (2 * C_N)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  let M : ℝ := if β = 0 then x ^ (-θ₁) else max (x ^ (-θ₁)) (x ^ (-θ₂))
  have hhalf : x ≤ M * E := by
    have h3 : C_N * x = g_s / 2 := by dsimp only [x]; field_simp [hC_N.ne']
    have h4 : g_s / 2 ≤ C_N * M * E := by
      change g_s ≤ C_N * (M * E + x) at hNash1
      linarith
    nlinarith [show 2 * C_N * x = g_s by dsimp only [x]; field_simp [hC_N.ne'],
      show C_N * M * E = 2 * C_N * ((M * E) / 2) by ring]
  have hstep_theta : ∀ θ : ℝ, A_nash ≤ (2 * C_N) ^ (-(1 + θ)) → x ≤ x ^ (-θ) * E →
      A_nash * g_s ^ (1 + θ) ≤ E := fun θ hAθ hdiv ↦ by
    have hrpow_pos : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx_pos _
    have hx_pow : x ^ (1 + θ) ≤ E := by
      calc x ^ (1 + θ) = x * x ^ θ := by rw [Real.rpow_add hx_pos, Real.rpow_one]
        _ = x / x ^ (-θ) := by rw [Real.rpow_neg hx_pos.le, div_inv_eq_mul]
        _ ≤ E := (div_le_iff₀ hrpow_pos).mpr (by linarith)
    have hx_eq : x ^ (1 + θ) = (2 * C_N) ^ (-(1 + θ)) * g_s ^ (1 + θ) := by
      dsimp only [x]
      rw [div_eq_mul_inv, Real.mul_rpow hgs.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity : 0 ≤ 2 * C_N),
        ← Real.rpow_neg (by positivity : 0 ≤ 2 * C_N), mul_comm]
    exact (mul_le_mul_of_nonneg_right hAθ (Real.rpow_nonneg hgs.le _)).trans (hx_eq ▸ hx_pow)
  dsimp only [M] at hhalf
  split_ifs at hhalf ⊢ with hβ
  · exact hstep_theta θ₁ hA1 hhalf
  · rcases le_total (x ^ (-θ₁)) (x ^ (-θ₂)) with hle | hle
    · rw [max_eq_right hle] at hhalf
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hA_nash.le).trans
        (hstep_theta θ₂ hA2 hhalf)
    · rw [max_eq_left hle] at hhalf
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hA_nash.le).trans
        (hstep_theta θ₁ hA1 hhalf)

/-- Nash inequality lower bound on the Dirichlet form along an orbit of `dirichletSemigroup`. -/
private lemma dirichletSemigroup_nash_form_lower (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_N : ℝ} (hC_N : 0 < C_N)
    (hNash : ∀ R > 0, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp u 2 volume → Integrable u volume →
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      ∫ x, u x ^ 2 ≤ C_N * (stableLikeScale β α R *
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u +
        R ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s : ℝ} (hs_pos : 0 < s) (f₁ : ↥(dirichletL2Submodule d D))
    (hf₁_int : Integrable (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hf₁_l1 : ∫ x, |(f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| = 1)
    (hgs : 0 < ‖(dirichletSemigroup hadm hD).op s f₁‖ ^ 2) :
    let θ₁ : ℝ := α / (d : ℝ)
    let θ₂ : ℝ := (2 : ℝ) / (d : ℝ)
    let A_nash : ℝ := min ((2 * C_N) ^ (-(1 + θ₁))) ((2 * C_N) ^ (-(1 + θ₂)))
    let g_s : ℝ := ‖(dirichletSemigroup hadm hD).op s f₁‖ ^ 2
    (if β = 0 then A_nash * g_s ^ (1 + θ₁)
     else A_nash * min (g_s ^ (1 + θ₁)) (g_s ^ (1 + θ₂))) ≤
      2 * (dirichletSemigroup hadm hD).form ((dirichletSemigroup hadm hD).op s f₁) := by
  intro θ₁ θ₂ A_nash g_s
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hA_nash : 0 < A_nash :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨hmem, _⟩ := dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm hD hs_pos f₁
  have hdom_T : (dirichletSemigroup hadm hD).op s f₁ ∈
      (dirichletSemigroup hadm hD).formDomain := by
    obtain ⟨q, hq⟩ := hmem
    rw [← hq, ContinuousLinearMap.coe_coe, dirichletL2ResolventOne_apply]
    exact (mem_formDomain_iff_mem_range_dirichletFormFst hadm hD).mpr
      ⟨dirichletFormResolventOne hadm D q, rfl⟩
  obtain ⟨hu_dom, hu_form⟩ := formDomain_mem_nonlocalDomain hadm hD hdom_T
  obtain ⟨hu_int, hu_l1⟩ := dirichletSemigroup_l1_contraction hadm hD hs_pos.le f₁ hf₁_int
  let u : EuclideanSpace ℝ (Fin d) → ℝ :=
    (((dirichletSemigroup hadm hD).op s f₁).1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hgs_eq : g_s = ∫ x, u x ^ 2 :=
    dirichletL2_norm_sq_eq d ((dirichletSemigroup hadm hD).op s f₁).1
  let x : ℝ := g_s / (2 * C_N)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  let R : ℝ := x ^ (-(d : ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos hx_pos _
  have hNash_R := hNash R hR u (Lp.memLp _) hu_int hu_dom
  have hL1_u : (∫ y, |u y|) ^ 2 ≤ 1 := by
    have h1 : ∫ y, |u y| ≤ 1 := hu_l1.trans_eq hf₁_l1
    have h0 : 0 ≤ ∫ y, |u y| := integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith
  have hR_negd : R ^ (-(d : ℝ)) = x := by
    dsimp only [R]; rw [← Real.rpow_mul hx_pos.le]; simp [hd_pos.ne']
  have hR_alpha : R ^ α = x ^ (-θ₁) := by
    dsimp only [R, θ₁]; rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hR_two : R ^ (2 : ℝ) = x ^ (-θ₂) := by
    dsimp only [R, θ₂]; rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hPhi : stableLikeScale β α R ≤
      if β = 0 then x ^ (-θ₁) else max (x ^ (-θ₁)) (x ^ (-θ₂)) := by
    split_ifs with hβ
    · rw [hβ, stableLikeScale_zero_eq α R hR, hR_alpha]
    · rw [← hR_alpha, ← hR_two]; exact stableLikeScale_le_max β α R hR
  have hform_eq : 2 * (dirichletSemigroup hadm hD).form
        ((dirichletSemigroup hadm hD).op s f₁) =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
    rw [← hu_form]; ring
  have hform_nn : 0 ≤ 2 * (dirichletSemigroup hadm hD).form
      ((dirichletSemigroup hadm hD).op s f₁) :=
    mul_nonneg zero_le_two ((dirichletSemigroup hadm hD).form_nonneg _)
  have hNash1 : g_s ≤ C_N * ((if β = 0 then x ^ (-θ₁) else max (x ^ (-θ₁)) (x ^ (-θ₂))) *
        (2 * (dirichletSemigroup hadm hD).form ((dirichletSemigroup hadm hD).op s f₁)) +
        x) := by
    have h1 := hNash_R
    rw [← hgs_eq, ← hform_eq] at h1
    have h2 : stableLikeScale β α R *
          (2 * (dirichletSemigroup hadm hD).form ((dirichletSemigroup hadm hD).op s f₁)) +
        R ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2 ≤
        (if β = 0 then x ^ (-θ₁) else max (x ^ (-θ₁)) (x ^ (-θ₂))) *
          (2 * (dirichletSemigroup hadm hD).form ((dirichletSemigroup hadm hD).op s f₁)) +
          x := by
      refine add_le_add (mul_le_mul_of_nonneg_right hPhi hform_nn) ?_
      rw [hR_negd]
      exact mul_le_of_le_one_right hx_pos.le hL1_u
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_N.le)
  exact nash_real_step β hgs hC_N hform_nn hA_nash (min_le_left _ _) (min_le_right _ _) hNash1

/-- Uniform $L^1 \to L^2$ ultracontractive decay for unit-$L^1$ functions in
`dirichletL2Submodule`. -/
private lemma dirichletSemigroup_l1_to_l2_unit (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_N : ℝ} (hC_N : 0 < C_N)
    (hNash : ∀ R > 0, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp u 2 volume → Integrable u volume →
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      ∫ x, u x ^ 2 ≤ C_N * (stableLikeScale β α R *
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u +
        R ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f₁ : ↥(dirichletL2Submodule d D))
    (hf₁_int : Integrable (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hf₁_l1 : ∫ x, |(f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| = 1) :
    let θ₁ : ℝ := α / (d : ℝ)
    let θ₂ : ℝ := (2 : ℝ) / (d : ℝ)
    let A_nash : ℝ := min ((2 * C_N) ^ (-(1 + θ₁))) ((2 * C_N) ^ (-(1 + θ₂)))
    let C₁_sq : ℝ := (A_nash * θ₁ * (1 / 4 : ℝ)) ^ (-1 / θ₁)
    let C₂_sq : ℝ := (A_nash * θ₂ * (1 / 4 : ℝ)) ^ (-1 / θ₂)
    ‖(dirichletSemigroup hadm hD).op t f₁‖ ≤
      Real.sqrt (max C₁_sq C₂_sq) * jumpUltraL1L2 β α d t := by
  intro θ₁ θ₂ A_nash C₁_sq C₂_sq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  have hθ₁ : 0 < θ₁ := div_pos hα₀ hd_pos
  have hθ₂ : 0 < θ₂ := div_pos zero_lt_two hd_pos
  have hθ₁₂ : θ₁ ≤ θ₂ := div_le_div_of_nonneg_right hα₂.le hd_pos.le
  have hA_nash : 0 < A_nash :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  have hC₁_pos : 0 < C₁_sq := Real.rpow_pos_of_pos (by positivity) _
  let g : ℝ → ℝ := fun s ↦ ‖(dirichletSemigroup hadm hD).op s f₁‖ ^ 2
  let E : ℝ → ℝ := fun s ↦ (dirichletSemigroup hadm hD).form ((dirichletSemigroup hadm hD).op s f₁)
  have hE_nn : ∀ s, 0 ≤ E s := fun s ↦ (dirichletSemigroup hadm hD).form_nonneg _
  have ha_lt : t / 2 < t := half_lt_self ht
  have ha_pos : 0 < t / 2 := half_pos ht
  have hcont : ContinuousOn g (Icc (t / 2) t) :=
    (((dirichletSemigroup hadm hD).continuousOn_orbit f₁).norm.pow 2).mono
      fun s hs ↦ ha_pos.le.trans hs.1
  have hderiv : ∀ s ∈ Ioc (t / 2) t, HasDerivAt g (-2 * E s) s := fun s hs ↦
    dirichletSemigroup_hasDerivAt_norm_sq hadm hD f₁ (half_pos ha_pos)
      ((half_lt_self ha_pos).trans hs.1)
  have hdini_nonpos : ∀ s ∈ Ioc (t / 2) t, ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), (g s - g (s - h)) / h < ε := fun s hs ε hε ↦ by
    have hlt : -2 * E s < ε := lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (hE_nn s)) hε
    exact (tendsto_left_slope_of_hasDerivAt (hderiv s hs)).eventually (Iio_mem_nhds hlt)
  have hC₁_rew : (A_nash * θ₁ * (t / 4)) ^ (-1 / θ₁) = C₁_sq * t ^ (-(d : ℝ) / α) := by
    have hprod : A_nash * θ₁ * (t / 4) = (A_nash * θ₁ * (1 / 4 : ℝ)) * t := by ring
    rw [hprod, Real.mul_rpow (by positivity) ht.le]
    dsimp only [C₁_sq]; congr 1; congr 1
    dsimp only [θ₁]; field_simp [hα₀.ne', hd_pos.ne']
  have hC₂_rew : (A_nash * θ₂ * (t / 4)) ^ (-1 / θ₂) = C₂_sq * t ^ (-(d : ℝ) / 2) := by
    have hprod : A_nash * θ₂ * (t / 4) = (A_nash * θ₂ * (1 / 4 : ℝ)) * t := by ring
    rw [hprod, Real.mul_rpow (by positivity) ht.le]
    dsimp only [C₂_sq]; congr 1; congr 1
    dsimp only [θ₂]; field_simp [hd_pos.ne']
  have hg_decay : g t ≤ max C₁_sq C₂_sq * (jumpUltraL1L2 β α d t) ^ 2 := by
    rw [jumpUltraL1L2_sq_eq β α d ht]
    by_cases hβ : β = 0
    · have hdini1 : ∀ s ∈ Ioc (t / 2) t, 0 < g s → ∀ ε > 0,
          ∀ᶠ h in nhdsWithin 0 (Ioi 0),
            (g s - g (s - h)) / h < -A_nash * (g s) ^ (1 + θ₁) + ε := by
        intro s hs hgs ε hε
        have hE := dirichletSemigroup_nash_form_lower hadm hC_N hNash hD (ha_pos.trans hs.1)
          f₁ hf₁_int hf₁_l1 hgs
        change (if β = 0 then A_nash * (g s) ^ (1 + θ₁) else _) ≤ 2 * E s at hE
        simp only [hβ, ↓reduceIte] at hE
        have hlt : -2 * E s < -A_nash * (g s) ^ (1 + θ₁) + ε := by linarith
        exact (tendsto_left_slope_of_hasDerivAt (hderiv s hs)).eventually (Iio_mem_nhds hlt)
      have hdec := dini_power_decay_le ha_lt hA_nash hθ₁ hcont hdini1
      have hsub : t - t / 2 = t / 2 := by ring
      rw [hsub] at hdec
      have hmono : (A_nash * θ₁ * (t / 2)) ^ (-1 / θ₁) ≤
          (A_nash * θ₁ * (t / 4)) ^ (-1 / θ₁) :=
        Real.rpow_le_rpow_of_nonpos (by positivity : 0 < A_nash * θ₁ * (t / 4))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ₁.le)
      have hbound := hdec.trans (hmono.trans_eq hC₁_rew)
      have hultra : jumpUltraL1LInfty β α d t = t ^ (-(d : ℝ) / α) := by
        simp [jumpUltraL1LInfty, hβ]
      rw [hultra]
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg ht.le _))
    · have hdini2 : ∀ s ∈ Ioc (t / 2) t, 0 < g s → ∀ ε > 0,
          ∀ᶠ h in nhdsWithin 0 (Ioi 0),
            (g s - g (s - h)) / h <
              -A_nash * min ((g s) ^ (1 + θ₁)) ((g s) ^ (1 + θ₂)) + ε := by
        intro s hs hgs ε hε
        have hE := dirichletSemigroup_nash_form_lower hadm hC_N hNash hD (ha_pos.trans hs.1)
          f₁ hf₁_int hf₁_l1 hgs
        change (if β = 0 then _ else A_nash * min ((g s) ^ (1 + θ₁)) ((g s) ^ (1 + θ₂))) ≤
          2 * E s at hE
        simp only [hβ, ↓reduceIte] at hE
        have hlt : -2 * E s < -A_nash * min ((g s) ^ (1 + θ₁)) ((g s) ^ (1 + θ₂)) + ε := by
          linarith
        exact (tendsto_left_slope_of_hasDerivAt (hderiv s hs)).eventually (Iio_mem_nhds hlt)
      have hdec := dini_twoRegime_power_decay_le ha_lt hA_nash hθ₁ hθ₁₂ hcont
        hdini_nonpos hdini2
      have hsub : (t - t / 2) / 2 = t / 4 := by ring
      rw [hsub, hC₁_rew, hC₂_rew] at hdec
      have hultra : jumpUltraL1LInfty β α d t = max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) := by
        simp [jumpUltraL1LInfty, hβ]
      rw [hultra]
      refine hdec.trans (max_le ?_ ?_)
      · exact mul_le_mul (le_max_left _ _) (le_max_left _ _)
          (Real.rpow_nonneg ht.le _) (le_max_of_le_left hC₁_pos.le)
      · exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
          (Real.rpow_nonneg ht.le _) (le_max_of_le_left hC₁_pos.le)
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (jumpUltraL1L2_nonneg β α d ht.le)) ?_
  rw [mul_pow, Real.sq_sqrt (le_max_of_le_left hC₁_pos.le)]
  exact hg_decay

/-- Uniform $L^1 \to L^2$ ultracontractive decay for the Dirichlet semigroup: there exists
$C_{1,2} > 0$ depending only on $(d, \beta, \alpha, \psi, \kappa)$ such that for all open $D$,
all $t > 0$, and all $f \in L^2_0(D) \cap L^1(\mathbb{R}^d)$,
$$\|T_t^D f\|_2 \le C_{1,2}\,\mathrm{jumpUltraL1L2}\,\beta\,\alpha\,d\,t\,\|f\|_1.$$ -/
theorem dirichletSemigroup_l1_to_l2_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      {t : ℝ}, 0 < t → ∀ (f : ↥(dirichletL2Submodule d D)),
      Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ‖(dirichletSemigroup hadm hD).op t f‖ ≤
        C * jumpUltraL1L2 β α d t * ∫ x, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hα₀ : 0 < α := hadm.alpha_pos
  obtain ⟨C_N, hC_N, hNash⟩ := exists_euclidean_nash_inequality hadm
  let θ₁ : ℝ := α / (d : ℝ)
  let θ₂ : ℝ := (2 : ℝ) / (d : ℝ)
  let A_nash : ℝ := min ((2 * C_N) ^ (-(1 + θ₁))) ((2 * C_N) ^ (-(1 + θ₂)))
  let C₁_sq : ℝ := (A_nash * θ₁ * (1 / 4 : ℝ)) ^ (-1 / θ₁)
  let C₂_sq : ℝ := (A_nash * θ₂ * (1 / 4 : ℝ)) ^ (-1 / θ₂)
  have hC₁_pos : 0 < C₁_sq := Real.rpow_pos_of_pos (by
    have : 0 < A_nash :=
      lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    have : 0 < θ₁ := div_pos hα₀ hd_pos
    positivity) _
  refine ⟨Real.sqrt (max C₁_sq C₂_sq), Real.sqrt_pos.mpr (lt_max_of_lt_left hC₁_pos),
    fun {D} hD {t} ht f hf_int ↦ ?_⟩
  let L1 : ℝ := ∫ x, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hL1_zero : L1 = 0
  · have hf_ae : (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hf_int.abs).mp
        hL1_zero |>.mono fun x hx ↦ abs_eq_zero.mp hx
    have hf0 : f = 0 := Subtype.ext (Lp.ext (hf_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm))
    rw [hf0, map_zero, norm_zero]
    rw [show ∫ x, |((0 : ↥(dirichletL2Submodule d D)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x| = 0 by
      have hz : (fun x ↦ |((0 : ↥(dirichletL2Submodule d D)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x|) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
        change ((0 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x =
          (0 : EuclideanSpace ℝ (Fin d) → ℝ) x at hx
        change |((0 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x| = 0
        rw [hx, Pi.zero_apply, abs_zero]
      rw [integral_congr_ae hz, integral_zero]]
    rw [mul_zero]
  have hL1_pos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm hL1_zero)
  let f₁ : ↥(dirichletL2Submodule d D) := L1⁻¹ • f
  have hf₁_int : Integrable (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    have hsm : (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ L1⁻¹ * (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      Lp.coeFn_smul L1⁻¹ f.1
    exact (hf_int.const_mul L1⁻¹).congr hsm.symm
  have hf₁_l1 : ∫ x, |(f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| = 1 := by
    have hsm : (fun x ↦ |(f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|) =ᵐ[volume]
        fun x ↦ L1⁻¹ * |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
      filter_upwards [Lp.coeFn_smul L1⁻¹ f.1] with x hx
      change ((L1⁻¹ • f.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (L1⁻¹ • (f.1 : EuclideanSpace ℝ (Fin d) → ℝ)) x at hx
      change |((L1⁻¹ • f.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x| =
        L1⁻¹ * |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|
      rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL1_pos)]
    rw [integral_congr_ae hsm, integral_const_mul, inv_mul_cancel₀ hL1_pos.ne']
  have hnorm_f1 := dirichletSemigroup_l1_to_l2_unit hadm hC_N hNash hD ht f₁ hf₁_int hf₁_l1
  have hf_eq : f = L1 • f₁ := Subtype.ext (by
    change f.1 = L1 • (L1⁻¹ • f.1)
    rw [smul_smul, mul_inv_cancel₀ hL1_pos.ne', one_smul])
  calc ‖(dirichletSemigroup hadm hD).op t f‖
      = ‖(dirichletSemigroup hadm hD).op t (L1 • f₁)‖ := by rw [← hf_eq]
    _ = L1 * ‖(dirichletSemigroup hadm hD).op t f₁‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hL1_nn]
    _ ≤ L1 * (Real.sqrt (max C₁_sq C₂_sq) * jumpUltraL1L2 β α d t) :=
      mul_le_mul_of_nonneg_left hnorm_f1 hL1_nn
    _ = Real.sqrt (max C₁_sq C₂_sq) * jumpUltraL1L2 β α d t * L1 := by ring

private lemma ae_abs_le_const_of_setIntegral_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u)
    (hu_int : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s → volume s < ⊤ →
      IntegrableOn u s volume)
    {C : ℝ} (_hC : 0 ≤ C)
    (hpos : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s → volume s < ⊤ →
      |∫ x in s, u x| ≤ C * volume.real s) :
    ∀ᵐ x ∂volume, |u x| ≤ C := by
  have hgt_zero : ∀ n N : ℕ,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N ∩
        {x | C + (n + 1 : ℝ)⁻¹ ≤ u x}) = 0 := fun n N ↦ by
    let s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N ∩ {x | C + (n + 1 : ℝ)⁻¹ ≤ u x}
    have hs_m : MeasurableSet s :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const hu)
    have hs_fin : volume s < ⊤ :=
      (measure_mono inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top
    by_contra hne
    have hs_pos : 0 < volume.real s := ENNReal.toReal_pos hne hs_fin.ne
    have h1 : (C + (n + 1 : ℝ)⁻¹) * volume.real s ≤ ∫ x in s, u x := by
      have hi : IntegrableOn u s volume := hu_int s hs_m hs_fin
      have hlo := setIntegral_mono_on (integrableOn_const hs_fin.ne) hi hs_m
        fun _ hx ↦ hx.2
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hlo
    have h2 : ∫ x in s, u x ≤ C * volume.real s := (le_abs_self _).trans (hpos s hs_m hs_fin)
    have hlt : C < C + (n + 1 : ℝ)⁻¹ :=
      lt_add_of_pos_right C (inv_pos.mpr (by positivity))
    linarith [mul_lt_mul_of_pos_right hlt hs_pos]
  have hlt_zero : ∀ n N : ℕ,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N ∩
        {x | u x ≤ -(C + (n + 1 : ℝ)⁻¹)}) = 0 := fun n N ↦ by
    let s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N ∩ {x | u x ≤ -(C + (n + 1 : ℝ)⁻¹)}
    have hs_m : MeasurableSet s :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_le hu measurable_const)
    have hs_fin : volume s < ⊤ :=
      (measure_mono inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top
    by_contra hne
    have hs_pos : 0 < volume.real s := ENNReal.toReal_pos hne hs_fin.ne
    have h1 : ∫ x in s, u x ≤ -(C + (n + 1 : ℝ)⁻¹) * volume.real s := by
      have hi : IntegrableOn u s volume := hu_int s hs_m hs_fin
      have hhi := setIntegral_mono_on hi (integrableOn_const hs_fin.ne) hs_m
        fun _ hx ↦ hx.2
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hhi
    have h2 : -(C * volume.real s) ≤ ∫ x in s, u x := (abs_le.mp (hpos s hs_m hs_fin)).1
    have hlt : C < C + (n + 1 : ℝ)⁻¹ :=
      lt_add_of_pos_right C (inv_pos.mpr (by positivity))
    linarith [mul_lt_mul_of_pos_right hlt hs_pos]
  have hU1 : volume (⋃ n : ℕ, ⋃ N : ℕ,
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N ∩ {x | C + (n + 1 : ℝ)⁻¹ ≤ u x}) = 0 :=
    measure_iUnion_null fun n ↦ measure_iUnion_null fun N ↦ hgt_zero n N
  have hU2 : volume (⋃ n : ℕ, ⋃ N : ℕ,
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N ∩ {x | u x ≤ -(C + (n + 1 : ℝ)⁻¹)}) = 0 :=
    measure_iUnion_null fun n ↦ measure_iUnion_null fun N ↦ hlt_zero n N
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hU1 hU2)
  change ¬ |u x| ≤ C at hx
  rw [not_le, lt_abs] at hx
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) N := by
    simpa [Metric.mem_ball, dist_zero_right] using hN
  rcases hx with hgt | hneg
  · left
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨N, hxB, ?_⟩⟩
    rw [one_div] at hn
    change C + ((n : ℝ) + 1)⁻¹ ≤ u x
    linarith
  · right
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hneg)
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨N, hxB, ?_⟩⟩
    rw [one_div] at hn
    change u x ≤ -(C + ((n : ℝ) + 1)⁻¹)
    linarith

/-- Uniform $L^2 \to L^\infty$ ultracontractivity for `dirichletSemigroup`: there exists $C > 0$
such that for every open $D$, $t > 0$, and $f \in L^2_0(D)$,
$|(T_t^D f)(x)| \le C\,\mathrm{jumpUltraL1L2}\,\beta\,\alpha\,d\,t\,\|f\|_2$
for a.e. $x \in \mathbb{R}^d$. -/
theorem dirichletSemigroup_l2_to_linfty_ae (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      {t : ℝ}, 0 < t → ∀ (f : ↥(dirichletL2Submodule d D)),
      ∀ᵐ x ∂volume,
        |((dirichletSemigroup hadm hD).op t f).1 x| ≤
          C * jumpUltraL1L2 β α d t * ‖f‖ := by
  obtain ⟨C, hC, hl12⟩ := dirichletSemigroup_l1_to_l2_le hadm
  refine ⟨C, hC, fun {D} hD {t} ht f ↦ ?_⟩
  let u := (dirichletSemigroup hadm hD).op t f
  have hu_int : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s → volume s < ⊤ →
      IntegrableOn (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) s volume := fun s _ hs_fin ↦ by
    have hsq : Integrable (fun x ↦ ((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) volume :=
      (Lp.memLp u.1).integrable_sq
    refine ((integrableOn_const hs_fin.ne (C := (1 : ℝ))).add hsq.integrableOn).mono'
      (Lp.stronglyMeasurable u.1).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    change |((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)| ≤
      1 + ((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2
    nlinarith [sq_nonneg (|(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| - 1),
      sq_abs ((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)]
  refine ae_abs_le_const_of_setIntegral_le (Lp.stronglyMeasurable u.1).measurable hu_int
    (mul_nonneg (mul_nonneg hC.le (jumpUltraL1L2_nonneg β α d ht.le)) (norm_nonneg f))
    fun s hs_m hs_fin ↦ ?_
  have hs_ind_mem : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hs_m.nullMeasurableSet 1 (Or.inr hs_fin.ne)
  let g0 : Lp ℝ 2 volume := hs_ind_mem.toLp (s.indicator (fun _ ↦ (1 : ℝ)))
  let g : ↥(dirichletL2Submodule d D) := restrictDirichletL2 hD.measurableSet g0
  have hg_ae : (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (D ∩ s).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [restrictDirichletL2_ae hD.measurableSet g0, MemLp.coeFn_toLp hs_ind_mem]
      with x hx1 hx2
    change (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      D.indicator (fun y ↦ (g0 : EuclideanSpace ℝ (Fin d) → ℝ) y) x at hx1
    change (g0 : EuclideanSpace ℝ (Fin d) → ℝ) x = s.indicator (fun _ ↦ (1 : ℝ)) x at hx2
    rw [hx1]
    by_cases hxD : x ∈ D <;> by_cases hxs : x ∈ s
    · simp [hxD, hxs, hx2]
    · simp [hxD, hxs, hx2]
    · simp [hxD, hxs]
    · simp [hxD, hxs]
  have hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine ((integrable_indicator_iff (hD.measurableSet.inter hs_m)).mpr
      (integrableOn_const ((measure_mono inter_subset_right).trans_lt hs_fin).ne)).congr
      hg_ae.symm
  have hg_l1 : ∫ x, |(g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ volume.real s := by
    have habs : (fun x ↦ |(g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|) =ᵐ[volume]
        (D ∩ s).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hg_ae] with x hx
      rw [hx]; by_cases h : x ∈ D ∩ s <;> simp [h]
    rw [integral_congr_ae habs, integral_indicator (hD.measurableSet.inter hs_m),
      setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_mono hs_fin.ne (measure_mono inter_subset_right)
  have hu_in_D : ∀ᵐ x, x ∉ D → (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
    (mem_dirichletL2Submodule_iff d D).mp u.2
  have hu_int_s : ∫ x in s, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = ⟪u, g⟫ := by
    rw [show ⟪u, g⟫ = ⟪u.1, g.1⟫ from rfl, dirichletL2_inner_eq d]
    have hcongr : (fun x ↦ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
        s.indicator (fun x ↦ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
      filter_upwards [hg_ae, hu_in_D] with x hgx hu0
      by_cases hxs : x ∈ s
      · by_cases hxD : x ∈ D
        · simp [hgx, hxs, hxD]
        · simp [hu0 hxD, hxs]
      · have hnot : x ∉ D ∩ s := fun h ↦ hxs h.2
        simp [hgx, hxs, hnot]
    rw [integral_congr_ae hcongr, integral_indicator hs_m]
  rw [hu_int_s]
  have hsym : ⟪u, g⟫ = ⟪f, (dirichletSemigroup hadm hD).op t g⟫ :=
    (dirichletSemigroup hadm hD).symm ht.le f g
  rw [hsym]
  calc |⟪f, (dirichletSemigroup hadm hD).op t g⟫|
      ≤ ‖f‖ * ‖(dirichletSemigroup hadm hD).op t g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (C * jumpUltraL1L2 β α d t * ∫ x, |(g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|) :=
      mul_le_mul_of_nonneg_left (hl12 hD ht g hg_int) (norm_nonneg f)
    _ ≤ ‖f‖ * (C * jumpUltraL1L2 β α d t * volume.real s) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg_l1 (mul_nonneg hC.le (jumpUltraL1L2_nonneg β α d ht.le)))
        (norm_nonneg f)
    _ = (C * jumpUltraL1L2 β α d t * ‖f‖) * volume.real s := by ring

/-- Uniform $L^1 \to L^\infty$ ultracontractivity for `dirichletSemigroup`: there exists $C > 0$
such that for every open $D$, $t > 0$, and $f \in L^2_0(D) \cap L^1(\mathbb{R}^d)$,
$|(T_t^D f)(x)| \le C\,\mathrm{jumpUltraL1LInfty}\,\beta\,\alpha\,d\,t \int_{\mathbb{R}^d} |f|$
for a.e. $x \in \mathbb{R}^d$. -/
theorem dirichletSemigroup_l1_to_linfty_ae (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      {t : ℝ}, 0 < t → ∀ (f : ↥(dirichletL2Submodule d D)),
      Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∀ᵐ x ∂volume,
        |((dirichletSemigroup hadm hD).op t f).1 x| ≤
          C * jumpUltraL1LInfty β α d t * ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y| := by
  obtain ⟨C₁, hC₁, hl12⟩ := dirichletSemigroup_l1_to_l2_le hadm
  obtain ⟨C₂, hC₂, hl2i⟩ := dirichletSemigroup_l2_to_linfty_ae hadm
  let C : ℝ := C₂ * C₁ * (2 : ℝ) ^ ((d : ℝ) / α)
  refine ⟨C, by positivity, fun {D} hD {t} ht f hf_int ↦ ?_⟩
  have ht2 : 0 < t / 2 := half_pos ht
  have h1 := hl12 hD ht2 f hf_int
  have h2 := hl2i hD ht2 ((dirichletSemigroup hadm hD).op (t / 2) f)
  have hrew : (dirichletSemigroup hadm hD).op (t / 2)
      ((dirichletSemigroup hadm hD).op (t / 2) f) = (dirichletSemigroup hadm hD).op t f := by
    rw [← (dirichletSemigroup hadm hD).op_add_apply ht2.le ht2.le, add_halves]
  rw [hrew] at h2
  filter_upwards [h2] with x hx
  refine hx.trans ?_
  have hmul : C₂ * jumpUltraL1L2 β α d (t / 2) *
        ‖(dirichletSemigroup hadm hD).op (t / 2) f‖ ≤
      C₂ * jumpUltraL1L2 β α d (t / 2) *
        (C₁ * jumpUltraL1L2 β α d (t / 2) *
          ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y|) :=
    mul_le_mul_of_nonneg_left h1
      (mul_nonneg hC₂.le (jumpUltraL1L2_nonneg β α d ht2.le))
  refine hmul.trans ?_
  have hsq : (jumpUltraL1L2 β α d (t / 2)) ^ 2 ≤
      (2 : ℝ) ^ ((d : ℝ) / α) * jumpUltraL1LInfty β α d t := by
    have hhalf := jumpUltraL1L2_half_le β hadm.alpha_pos hadm.alpha_lt_two d ht
    have hpow := pow_le_pow_left₀ (jumpUltraL1L2_nonneg β α d ht2.le) hhalf 2
    rw [mul_pow, jumpUltraL1L2_sq_eq β α d ht,
      ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / (2 * α))) 2,
      ← Real.rpow_mul zero_le_two] at hpow
    have hexp : (d : ℝ) / (2 * α) * (2 : ℕ) = (d : ℝ) / α := by
      push_cast; field_simp [hadm.alpha_pos.ne']
    rwa [hexp] at hpow
  have hL1_nn : 0 ≤ ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  calc C₂ * jumpUltraL1L2 β α d (t / 2) *
        (C₁ * jumpUltraL1L2 β α d (t / 2) * ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y|)
      = (C₂ * C₁) * (jumpUltraL1L2 β α d (t / 2)) ^ 2 *
          ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y| := by ring
    _ ≤ (C₂ * C₁) * ((2 : ℝ) ^ ((d : ℝ) / α) * jumpUltraL1LInfty β α d t) *
          ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₂.le hC₁.le)) hL1_nn
    _ = C * jumpUltraL1LInfty β α d t * ∫ y, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y| := by
      dsimp only [C]; ring

end Ultracontractivity

end ProbabilityTheory

