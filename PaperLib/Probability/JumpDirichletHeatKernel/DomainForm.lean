module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainApprox
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceForm

/-!
# Killed-Semigroup Dirichlet Form Identification on Regular Open Domains

Establishes exact identification of the killed-semigroup Dirichlet form
`semigroupForm (killedSemigroup hsys hD)` with
`(1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ` (acting on zero-extended functions)
for every open set `D ⊆ ℝᵈ` satisfying `HasLocalInwardTranslation D`:

- `semigroupForm_killed_le_half_dirichletForm`
- `semigroupFormDom_killed_iff`
- `semigroupForm_killed_eq`
- `semigroupFormBilin_killed_eq`
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 3. Killed-Semigroup Dirichlet Form Identification on Regular Open Domains -/

section KilledDomainIdentification

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma dirichletForm_quad_young (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤
      (1 + δ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u +
        (1 + δ⁻¹) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - u x) (fun x ↦ v x - u x) := by
  have hd := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff hv hu
  have hint_v : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hv.2
  have hint_u : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hu.2
  have hint_d : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((v q.1 - u q.1) - (v q.2 - u q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hd.2
  have hEv : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v =
      ∫ q, (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hv]; simp
  have hEu : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u =
      ∫ q, (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hu]; simp
  have hEd : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ v x - u x) (fun x ↦ v x - u x) =
      ∫ q, ((v q.1 - u q.1) - (v q.2 - u q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hd]; simp
  have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        (1 + δ) * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
        (1 + δ⁻¹) * (((v q.1 - u q.1) - (v q.2 - u q.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) := fun q ↦ by
    have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff q.1 q.2
    set a := u q.1 - u q.2
    set b := (v q.1 - u q.1) - (v q.2 - u q.2)
    have hab : v q.1 - v q.2 = a + b := by dsimp only [a, b]; ring
    have hsq_le : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
      have hdiv : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
      have hid : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
        field_simp [hδ.ne']; ring
      linarith
    rw [hab]
    nlinarith [mul_le_mul_of_nonneg_right hsq_le hJ]
  have hle := integral_mono hint_v ((hint_u.const_mul (1 + δ)).add (hint_d.const_mul (1 + δ⁻¹))) hpt
  dsimp only [Pi.add_apply] at hle
  rwa [integral_add (hint_u.const_mul (1 + δ)) (hint_d.const_mul (1 + δ⁻¹)),
    integral_const_mul, integral_const_mul, ← hEv, ← hEu, ← hEd] at hle

private lemma memLp_volume_of_ae_zero_outside {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) {u : Lp ℝ 2 (volume.restrict D)} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_ae_D : v =ᵐ[volume.restrict D] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → v x = 0) :
    MemLp v 2 volume := by
  let uExt := TauCeti.extendByZeroLpₗᵢ ℝ volume hD_open.nullMeasurableSet (subset_univ D) u
  have huExt_ae := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hD_open.nullMeasurableSet (subset_univ D) u
  simp only [Measure.restrict_univ] at huExt_ae
  have hD_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∈ D → v x = u x :=
    (ae_restrict_iff' hD_open.measurableSet).mp hv_ae_D
  have hv_ae_ext : v =ᵐ[volume] (uExt : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [huExt_ae, hD_ae, hv_zero] with x hext hxD hx0
    rw [hext]
    by_cases hmem : x ∈ D
    · simp [Set.indicator_of_mem hmem, hxD hmem]
    · simp [Set.indicator_of_notMem hmem, hx0 hmem]
  have huExt_Lp : MemLp (uExt : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa [Measure.restrict_univ] using Lp.memLp uExt
  exact huExt_Lp.ae_eq hv_ae_ext.symm

/-- Killed-semigroup form upper bound on any open set `D` satisfying `HasLocalInwardTranslation`:
if `u ∈ L²(D)` has a zero-extended measurable representative `v ∈ ℱ(ℝᵈ)`, then
`u ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen)` and
`semigroupForm u ≤ (1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v`. -/
theorem semigroupForm_killed_le_half_dirichletForm (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {u : Lp ℝ 2 (volume.restrict D)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_ae_D : v =ᵐ[volume.restrict D] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → v x = 0) :
    u ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen) ∧
      semigroupForm (killedSemigroup hsys hD.isOpen) u ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v := by
  let S := killedSemigroup hsys hD.isOpen
  have hv_Lp_vol : MemLp v 2 volume := memLp_volume_of_ae_zero_outside hD.isOpen hv_ae_D hv_zero
  have hchoose : ∀ n : ℕ, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport f ∧ tsupport f ⊆ D ∧ LipschitzWith K f ∧
        ∫ x, (f x - v x) ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ f x - v x) (fun x ↦ f x - v x) <
          (1 / ((n : ℝ) + 1)) ^ 2 := fun n ↦ by
    obtain ⟨f, K, h1, h2, h3, _, h4, h5⟩ :=
      exists_ccLip_approx_of_hasLocalInwardTranslation hsys.admissible hD hv_Lp_vol hv_dom hv_zero
        (by positivity : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2)
    exact ⟨f, K, h1, h2, h3, h4, h5⟩
  choose f K hf_supp hf_D hf_lip hf_L2 hf_E using hchoose
  let F : ℕ → Lp ℝ 2 (volume.restrict D) := fun n ↦
    (memLp_two_of_continuous_hasCompactSupport (D := D)
      (hf_lip n).continuous (hf_supp n)).toLp (f n)
  have hF_lim : Tendsto F atTop (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsq : ‖F n - u‖ ^ 2 ≤ ∫ x, (f n x - v x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ x in D, ⟪(F n - u : Lp ℝ 2 (volume.restrict D)) x,
            (F n - u : Lp ℝ 2 (volume.restrict D)) x⟫_ℝ =
          ∫ x in D, (f n x - v x) ^ 2 := by
        refine integral_congr_ae ?_
        have h1 := (memLp_two_of_continuous_hasCompactSupport (D := D) (hf_lip n).continuous
          (hf_supp n)).coeFn_toLp
        filter_upwards [Lp.coeFn_sub (F n) u, h1, hv_ae_D] with x hsub hx1 hxv
        simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial] at hsub ⊢
        rw [hsub, hx1, hxv, sq]
      rw [hcongr]
      have hf_Lp : MemLp (f n) 2 volume :=
        (memLp_two_iff_integrable_sq (hf_lip n).continuous.aestronglyMeasurable).mpr
          (((hf_lip n).continuous.pow 2).integrable_of_hasCompactSupport
            ((hf_supp n).comp_left (zero_pow two_ne_zero)))
      exact setIntegral_le_integral (hf_Lp.sub hv_Lp_vol).integrable_sq
        (ae_of_all _ fun x ↦ sq_nonneg _)
    have hlt : ‖F n - u‖ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := hsq.trans_lt (hf_L2 n)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [norm_nonneg (F n - u)]
  have hF_form : ∀ n : ℕ, F n ∈ semigroupFormDom S ∧
      semigroupForm S (F n) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ (f n) (f n) := fun n ↦
    semigroupForm_killed_ccLip hsys hD.isOpen (hf_supp n) (hf_lip n) (hf_D n)
  have hstep_δ : ∀ {δ : ℝ}, 0 < δ →
      u ∈ semigroupFormDom S ∧
        semigroupForm S u ≤
          (1 / 2 : ℝ) * ((1 + δ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v + δ) :=
    fun {δ} hδ ↦ by
      have htend : Tendsto (fun n : ℕ ↦ (1 + δ⁻¹) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (1 + δ⁻¹)
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
      have hshift : Tendsto (fun n : ℕ ↦ F (n + N)) atTop (nhds u) :=
        hF_lim.comp (tendsto_add_atTop_nat N)
      refine semigroupForm_le_liminf hshift (fun n ↦ (hF_form (n + N)).1) (fun n ↦ ?_)
      rw [(hF_form (n + N)).2]
      have hf_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
        (hf_supp (n + N)) (hf_lip (n + N))
      have hy := dirichletForm_quad_young hsys.admissible hv_dom hf_dom hδ
      have h1d : 0 < 1 + δ⁻¹ := by positivity
      have hlt1 := mul_lt_mul_of_pos_left (hf_E (n + N)) h1d
      have hlt2 := hN (n + N) (Nat.le_add_left N n)
      linarith
  refine ⟨(hstep_δ zero_lt_one).1, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set E0 := nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v
  have hE0 : 0 ≤ E0 := nonlocalEuclideanDirichletForm_self_nonneg
    hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff Set.univ v
  set δ : ℝ := ε / (E0 + 1)
  have hδ : 0 < δ := by positivity
  have hle := (hstep_δ hδ).2
  have hδ_mul : δ * (E0 + 1) = ε := div_mul_cancel₀ ε (by linarith)
  linarith

/-- Exact killed-semigroup form domain characterization on any open set `D` with
`HasLocalInwardTranslation D`: `u ∈ semigroupFormDom` iff its zero-extended measurable
representative `v` lies in `nonlocalEuclideanDirichletDomain β α ψ κ Set.univ`. -/
theorem semigroupFormDom_killed_iff (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {u : Lp ℝ 2 (volume.restrict D)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v)
    (hv_ae_D : v =ᵐ[volume.restrict D] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → v x = 0) :
    u ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen) ↔
      v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  constructor
  · intro hu
    have hpos_dom : posPartLp u ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen) :=
      (semigroupForm_killed_comp_le hsys hD.isOpen _ isNormalContraction_posPart hu).1
    have hneg_dom : negPartLp u ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen) :=
      (semigroupForm_killed_comp_le hsys hD.isOpen _ isNormalContraction_negPart hu).1
    have hpos_ext := (semigroupForm_ambient_extendByZero_le hsys hD.isOpen
      (posPartLp_nonneg_ae u) hpos_dom).1
    have hneg_ext := (semigroupForm_ambient_extendByZero_le hsys hD.isOpen
      (negPartLp_nonneg_ae u) hneg_dom).1
    have hD_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∈ D → v x = u x :=
      (ae_restrict_iff' hD.isOpen.measurableSet).mp hv_ae_D
    have hmk_ae : ∀ (w : Lp ℝ 2 (volume.restrict D)) (g : ℝ → ℝ),
        g 0 = 0 → (w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] (fun x ↦ g (u x)) →
        (fun x ↦ g (v x)) =ᵐ[volume]
          (TauCeti.extendByZeroLpₗᵢ ℝ volume hD.isOpen.nullMeasurableSet (subset_univ D) w :
            EuclideanSpace ℝ (Fin d) → ℝ) := fun w g hg0 hw_ae ↦ by
      have hext := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hD.isOpen.nullMeasurableSet (subset_univ D) w
      simp only [Measure.restrict_univ] at hext
      have hwD := (ae_restrict_iff' hD.isOpen.measurableSet).mp hw_ae
      filter_upwards [hext, hD_ae, hv_zero, hwD] with x hx1 hxD hx0 hxw
      rw [hx1]
      by_cases hm : x ∈ D
      · simp [Set.indicator_of_mem hm, hxw hm, hxD hm]
      · simp [Set.indicator_of_notMem hm, hx0 hm, hg0]
    have hvp_dom : (fun x ↦ max (v x) 0) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      (semigroupFormDom_ambient_iff hsys (hv_meas.max measurable_const)
        (hmk_ae (posPartLp u) (fun t ↦ max t 0) (max_self 0) (coeFn_posPartLp u))).mp hpos_ext
    have hvn_dom : (fun x ↦ max (-v x) 0) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      (semigroupFormDom_ambient_iff hsys (hv_meas.neg.max measurable_const)
        (hmk_ae (negPartLp u) (fun t ↦ max (-t) 0) (by simp) (coeFn_negPartLp u))).mp hneg_ext
    have hv_eq : v = fun x ↦ max (v x) 0 - max (-v x) 0 := by
      ext x
      rcases le_total (v x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    rw [hv_eq]
    exact mem_nonlocalEuclideanDirichletDomain_sub hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hvp_dom hvn_dom
  · intro hv_dom
    exact (semigroupForm_killed_le_half_dirichletForm hsys hD hv_dom hv_ae_D hv_zero).1

/-- Exact killed-semigroup quadratic form identification on any open set `D` with
`HasLocalInwardTranslation D`:
`semigroupForm (killedSemigroup hsys hD.isOpen) u = (1 / 2) * ℰ_{ℝᵈ}(v, v)`. -/
theorem semigroupForm_killed_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {u : Lp ℝ 2 (volume.restrict D)}
    (hu : u ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v)
    (hv_ae_D : v =ᵐ[volume.restrict D] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → v x = 0) :
    semigroupForm (killedSemigroup hsys hD.isOpen) u =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v := by
  let S := killedSemigroup hsys hD.isOpen
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (semigroupFormDom_killed_iff hsys hD hv_meas hv_ae_D hv_zero).mp hu
  have hup := (semigroupForm_killed_le_half_dirichletForm hsys hD hv_dom hv_ae_D hv_zero).2
  have hv_Lp_vol : MemLp v 2 volume := memLp_volume_of_ae_zero_outside hD.isOpen hv_ae_D hv_zero
  -- For any `δ > 0`, show `(1 / 2) * E(v) ≤ (1 + δ) * Q(u)` by `C_c^{Lip}(D)` approximation,
  -- `dirichletForm_quad_young`, and `semigroupForm_sqrt_triangle`.
  have hlow_δ : ∀ {δ : ℝ}, 0 < δ →
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤
        (1 + δ) ^ 2 * semigroupForm S u := fun {δ} hδ ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set γ : ℝ := ε / ((2 + δ) * (1 + δ⁻¹))
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    obtain ⟨f, K, hf_supp, hf_D, hf_lip, _, _, hf_E⟩ :=
      exists_ccLip_approx_of_hasLocalInwardTranslation hsys.admissible hD hv_Lp_vol hv_dom
        hv_zero hγ_pos
    let F : Lp ℝ 2 (volume.restrict D) :=
      (memLp_two_of_continuous_hasCompactSupport (D := D) hf_lip.continuous hf_supp).toLp f
    obtain ⟨hF_dom, hF_eq⟩ := semigroupForm_killed_ccLip hsys hD.isOpen hf_supp hf_lip hf_D
    have hf_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
      hf_supp hf_lip
    have hdiff_dom := mem_nonlocalEuclideanDirichletDomain_sub hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hf_dom hv_dom
    have hdiff_ae_D : (fun x ↦ f x - v x) =ᵐ[volume.restrict D]
        ((F - u : Lp ℝ 2 (volume.restrict D)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
      have hF_ae := (memLp_two_of_continuous_hasCompactSupport (D := D) hf_lip.continuous
        hf_supp).coeFn_toLp
      filter_upwards [Lp.coeFn_sub F u, hF_ae, hv_ae_D] with x hsub hxF hxv
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hxF, hxv]
    have hdiff_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → f x - v x = 0 := by
      filter_upwards [hv_zero] with x hx0 hnot
      have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (hf_D hm))
      rw [hf0, hx0 hnot, sub_self]
    have hdiff_form := semigroupForm_killed_le_half_dirichletForm hsys hD hdiff_dom hdiff_ae_D
      hdiff_zero
    have htri := semigroupForm_sqrt_triangle (killedSemigroup_inner_comm hsys hD.isOpen)
      hu hdiff_form.1
    rw [add_sub_cancel, hF_eq] at htri
    have hsq_tri : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f ≤
        (1 + δ) * semigroupForm S u + (1 + δ⁻¹) * semigroupForm S (F - u) := by
      have hEf_nn := nonlocalEuclideanDirichletForm_self_nonneg hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff Set.univ f
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rw [Real.sq_sqrt (by positivity)] at h1
      have hQu_nn := semigroupForm_nonneg S u
      have hQd_nn := semigroupForm_nonneg S (F - u)
      have hy : (Real.sqrt (semigroupForm S u) + Real.sqrt (semigroupForm S (F - u))) ^ 2 ≤
          (1 + δ) * semigroupForm S u + (1 + δ⁻¹) * semigroupForm S (F - u) := by
        set a := Real.sqrt (semigroupForm S u)
        set b := Real.sqrt (semigroupForm S (F - u))
        have hsq1 : a ^ 2 = semigroupForm S u := Real.sq_sqrt hQu_nn
        have hsq2 : b ^ 2 = semigroupForm S (F - u) := Real.sq_sqrt hQd_nn
        rw [← hsq1, ← hsq2]
        have hdiv : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
        have hid : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
          field_simp [hδ.ne']; ring
        linarith
      exact h1.trans hy
    have hsym_vf : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - f x) (fun x ↦ v x - f x) =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ f x - v x) (fun x ↦ f x - v x) := by
      have hvfd := mem_nonlocalEuclideanDirichletDomain_sub hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff hv_dom hf_dom
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hvfd,
        nonlocalEuclideanDirichletForm_self_eq_integral_prod hdiff_dom]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only; ring
    have hquad := dirichletForm_quad_young hsys.admissible hf_dom hv_dom hδ
    rw [hsym_vf] at hquad
    set Ed := nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ f x - v x)
      (fun x ↦ f x - v x)
    have hcoeff : 0 < (2 + δ) * (1 + δ⁻¹) := by positivity
    have hEd_mul : (2 + δ) * (1 + δ⁻¹) * Ed < ε := by
      have h1 := mul_lt_mul_of_pos_left hf_E hcoeff
      have h2 : (2 + δ) * (1 + δ⁻¹) * γ = ε := mul_div_cancel₀ ε hcoeff.ne'
      linarith
    have hcomb : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤
        (1 + δ) ^ 2 * semigroupForm S u +
          (1 + δ) * ((1 + δ⁻¹) * semigroupForm S (F - u)) +
          (1 / 2 : ℝ) * ((1 + δ⁻¹) * Ed) := by
      have h1 : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤
          (1 + δ) * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f) +
            (1 / 2 : ℝ) * ((1 + δ⁻¹) * Ed) := by linarith
      nlinarith
    have hbound_err : (1 + δ) * ((1 + δ⁻¹) * semigroupForm S (F - u)) +
        (1 / 2 : ℝ) * ((1 + δ⁻¹) * Ed) ≤ (1 / 2 : ℝ) * ((2 + δ) * (1 + δ⁻¹) * Ed) := by
      have h1d : 0 < (1 + δ) * (1 + δ⁻¹) := by positivity
      have h2 : (1 + δ) * ((1 + δ⁻¹) * semigroupForm S (F - u)) ≤
          (1 + δ) * ((1 + δ⁻¹) * ((1 / 2 : ℝ) * Ed)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdiff_form.2 (by positivity)) (by positivity)
      linarith
    linarith
  have hlow : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤
      semigroupForm S u := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set Q := semigroupForm S u
    have hQ : 0 ≤ Q := semigroupForm_nonneg S u
    set δ : ℝ := min 1 (ε / (3 * (Q + 1)))
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hle := hlow_δ hδ
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (3 * (Q + 1)) := min_le_right _ _
    have h3 : (2 + δ) * δ * Q ≤ ε := by
      have h1 : (2 + δ) * δ ≤ 3 * δ := by nlinarith
      have h2 : 3 * δ * (Q + 1) ≤ ε := by
        have hpos : 0 < 3 * (Q + 1) := by positivity
        have := (le_div_iff₀ hpos).mp hδ2
        linarith
      nlinarith
    have hexp : (1 + δ) ^ 2 * Q = Q + (2 + δ) * δ * Q := by ring
    linarith
  exact le_antisymm hup hlow

/-- Exact killed-semigroup bilinear form identification on any open set `D` with
`HasLocalInwardTranslation D`:
`semigroupFormBilin (killedSemigroup hsys hD.isOpen) u₁ u₂ = (1 / 2) * ℰ_{ℝᵈ}(v₁, v₂)`. -/
theorem semigroupFormBilin_killed_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {u₁ u₂ : Lp ℝ 2 (volume.restrict D)}
    (hu₁ : u₁ ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen))
    (hu₂ : u₂ ∈ semigroupFormDom (killedSemigroup hsys hD.isOpen))
    {v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hv₁_ae_D : v₁ =ᵐ[volume.restrict D] (u₁ : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv₂_ae_D : v₂ =ᵐ[volume.restrict D] (u₂ : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv₁_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → v₁ x = 0)
    (hv₂_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → v₂ x = 0) :
    semigroupFormBilin (killedSemigroup hsys hD.isOpen) u₁ u₂ =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂ := by
  have hv₁_dom := (semigroupFormDom_killed_iff hsys hD hv₁_meas hv₁_ae_D hv₁_zero).mp hu₁
  have hv₂_dom := (semigroupFormDom_killed_iff hsys hD hv₂_meas hv₂_ae_D hv₂_zero).mp hu₂
  have hadd_ae_D : (v₁ + v₂) =ᵐ[volume.restrict D]
      ((u₁ + u₂ : _) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hv₁_ae_D, hv₂_ae_D, Lp.coeFn_add u₁ u₂] with x h1 h2 ha
    simp only [Pi.add_apply] at ha ⊢
    rw [ha, h1, h2]
  have hsub_ae_D : (v₁ - v₂) =ᵐ[volume.restrict D]
      ((u₁ - u₂ : _) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hv₁_ae_D, hv₂_ae_D, Lp.coeFn_sub u₁ u₂] with x h1 h2 hs
    simp only [Pi.sub_apply] at hs ⊢
    rw [hs, h1, h2]
  have hadd_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → (v₁ + v₂) x = 0 := by
    filter_upwards [hv₁_zero, hv₂_zero] with x h1 h2 hn
    simp [Pi.add_apply, h1 hn, h2 hn]
  have hsub_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ D → (v₁ - v₂) x = 0 := by
    filter_upwards [hv₁_zero, hv₂_zero] with x h1 h2 hn
    simp [Pi.sub_apply, h1 hn, h2 hn]
  have hQ_add := semigroupForm_killed_eq hsys hD (semigroupFormDom_add hu₁ hu₂)
    (hv₁_meas.add hv₂_meas) hadd_ae_D hadd_zero
  have hQ_sub := semigroupForm_killed_eq hsys hD (semigroupFormDom_sub hu₁ hu₂)
    (hv₁_meas.sub hv₂_meas) hsub_ae_D hsub_zero
  have hadd_dom := mem_nonlocalEuclideanDirichletDomain_add hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff hv₁_dom hv₂_dom
  have hsub_dom := mem_nonlocalEuclideanDirichletDomain_sub hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff hv₁_dom hv₂_dom
  have hint_add : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((v₁ q.1 + v₂ q.1) - (v₁ q.2 + v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by simpa [univ_prod_univ, integrableOn_univ] using hadd_dom.2
  have hint_sub : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((v₁ q.1 - v₂ q.1) - (v₁ q.2 - v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by simpa [univ_prod_univ, integrableOn_univ] using hsub_dom.2
  have hE_add : nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v₁ + v₂) (v₁ + v₂) =
      ∫ q, ((v₁ q.1 + v₂ q.1) - (v₁ q.2 + v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    change nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ v₁ x + v₂ x) (fun x ↦ v₁ x + v₂ x) = _
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hadd_dom]; simp
  have hE_sub : nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v₁ - v₂) (v₁ - v₂) =
      ∫ q, ((v₁ q.1 - v₂ q.1) - (v₁ q.2 - v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    change nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ v₁ x - v₂ x) (fun x ↦ v₁ x - v₂ x) = _
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hsub_dom]; simp
  have hE_bi : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂ =
      ∫ q, (v₁ q.1 - v₁ q.2) * (v₂ q.1 - v₂ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hv₁_dom hv₂_dom]; simp
  have hpol : nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v₁ + v₂) (v₁ + v₂) -
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v₁ - v₂) (v₁ - v₂) =
      4 * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂ := by
    rw [hE_add, hE_sub, hE_bi, ← integral_sub hint_add hint_sub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; ring
  rw [semigroupFormBilin_def, hQ_add, hQ_sub]
  linarith

end KilledDomainIdentification

end ProbabilityTheory
