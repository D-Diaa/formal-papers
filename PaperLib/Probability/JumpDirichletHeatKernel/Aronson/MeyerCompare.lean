module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.MeyerTrunc

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Beurling–Deny Positivity, Sub-Markovianity, and Meyer's Semigroup Comparison

Under standard Lean axioms, comparison and regularity theory for the Meyer-truncated jump
semigroup $Q_\rho$ and
killed truncated jump semigroup $S_\rho$:

* Section 1: Beurling–Deny positivity, order comparison, and sub-Markovianity on resolvents
  $R_\lambda^{S_\rho} f \le R_\lambda^{Q_\rho} f \le M / \lambda$.
* Section 2: Post–Widder transfer to $Q_\rho(t)$ and $S_\rho(t)$ ($t \ge 0$), $L^1$-contractivity
  of $Q_\rho(t)$ and $S_\rho(t)$, Meyer's comparison inequality
  $\langle g, P_t f \rangle \le \langle g, Q_\rho(t) f \rangle + t L_3 j(\rho) (\int f)(\int g)$,
  bounded nonnegative measurable Dirichlet representatives, and positive-time differentiability of
  $s \mapsto \langle v, Q_\rho(s) f \rangle$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Beurling–Deny Positivity, Comparison, and Sub-Markovianity on Resolvents -/

section BeurlingDenyResolvent

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| :=
  ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2 a b

private lemma isNormalContraction_excess {c : ℝ} (hc : 0 ≤ c) :
    IsNormalContraction (fun a : ℝ ↦ max (a - c) 0) := by
  rw [isNormalContraction_iff_abs_sub_le]
  refine ⟨by simp [hc], fun a b ↦ ?_⟩
  exact (abs_max_zero_sub_le (a - c) (b - c)).trans_eq (by ring_nf)

private lemma memLp_two_comp_normalContraction {φ : ℝ → ℝ} (hφ : IsNormalContraction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 volume) :
    MemLp (φ ∘ w) 2 volume := by
  have hsm : AEStronglyMeasurable (φ ∘ w) volume :=
    hφ.2.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  refine hw.mono hsm (ae_of_all _ fun x ↦ ?_)
  have h0 := (isNormalContraction_iff_abs_sub_le φ).mp hφ
  have hle := h0.2 (w x) 0
  rw [h0.1, sub_zero, sub_zero] at hle
  simpa only [Function.comp_def, Real.norm_eq_abs] using hle

private lemma truncDirichletForm_negPart_nonpos (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncDirichletForm β α ψ κ ρ (fun x ↦ max (-w x) 0) w ≤ 0 := by
  refine integral_nonpos fun x ↦ integral_nonpos fun y ↦ ?_
  have hJ := aronsonTruncJK_nonneg hψ hκ ρ x y
  have hanti : (max (-w x) 0 - max (-w y) 0) * (w x - w y) ≤ 0 := by
    rcases le_total (w x) (w y) with hxy | hyx
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (max_le_max_right 0 (neg_le_neg hxy))) (sub_nonpos.mpr hxy)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (max_le_max_right 0 (neg_le_neg hyx))) (sub_nonneg.mpr hyx)
  exact mul_nonpos_of_nonpos_of_nonneg hanti hJ

private lemma truncDirichletForm_excess_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ c : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ truncDirichletForm β α ψ κ ρ (fun x ↦ max (w x - c) 0) w := by
  refine integral_nonneg fun x ↦ integral_nonneg fun y ↦ ?_
  have hJ := aronsonTruncJK_nonneg hψ hκ ρ x y
  have hmono : 0 ≤ (max (w x - c) 0 - max (w y - c) 0) * (w x - w y) := by
    rcases le_total (w x) (w y) with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (max_le_max_right 0 (sub_le_sub_right hxy c))) (sub_nonpos.mpr hxy)
    · exact mul_nonneg
        (sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hyx c))) (sub_nonneg.mpr hyx)
  exact mul_nonneg hmono hJ

private lemma ae_nonneg_of_integral_negPart_sq_nonpos {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : MemLp w 2 volume) (hle : ∫ x, (max (-w x) 0) ^ 2 ≤ 0) :
    ∀ᵐ x, 0 ≤ w x := by
  have hv := memLp_two_comp_normalContraction isNormalContraction_negPart hw
  have hint : Integrable (fun x ↦ (max (-w x) 0) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have h0 : ∫ x, (max (-w x) 0) ^ 2 = 0 :=
    le_antisymm hle (integral_nonneg fun x ↦ sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).mp h0
  filter_upwards [hae] with x hx
  have hmax : max (-w x) 0 = 0 := sq_eq_zero_iff.mp hx
  linarith [le_max_left (-w x) 0]

/-- Beurling–Deny positivity for the resolvent of $Q_\rho$. -/
lemma truncSemigroup_resolvent_nonneg (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ x, 0 ≤ (truncSemigroup hsys hρ).resolvent lam f x := by
  let Q := truncSemigroup hsys hρ
  have hres := Q.resolvent_mem_formDomain_and_bilinearForm hlam f
  have hP_dom : Q.resolvent lam f ∈ (jumpContractionSemigroup hsys).formDomain :=
    (truncSemigroup_formDomain_eq hsys hρ _).mp hres.1
  obtain ⟨w, hw_L2, hw_dom, hw_ae, _⟩ :=
    hsys.exists_mem_dirichletDomain_of_mem_formDomain hP_dom
  have hw_eq : Q.resolvent lam f = hw_L2.toLp w :=
    Lp.ext (hw_ae.symm.trans (MemLp.coeFn_toLp hw_L2).symm)
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-w x) 0
  have hv_L2 : MemLp v 2 volume :=
    memLp_two_comp_normalContraction isNormalContraction_negPart hw_L2
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff isNormalContraction_negPart hw_dom
  have hv_Q : hv_L2.toLp v ∈ Q.formDomain :=
    (truncSemigroup_formDomain_eq hsys hρ _).mpr
      (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
  have hvar := hres.2 hv_Q
  rw [hw_eq, truncSemigroup_bilinearForm_eq hsys hρ hv_L2 hw_L2 hv_dom hw_dom] at hvar
  have h1 : ⟪hv_L2.toLp v, hw_L2.toLp w⟫ = -∫ x, (v x) ^ 2 := by
    rw [L2_inner_eq_integral, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hw_L2] with x hxv hxw
    rw [hxv, hxw]; dsimp only [v]
    rcases le_total (w x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_right (neg_nonpos.mpr h)]; ring
  have h2 : 0 ≤ ⟪hv_L2.toLp v, f⟫ := by
    rw [L2_inner_eq_integral]
    refine integral_nonneg_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, hf] with x hxv hxf
    rw [hxv]; exact mul_nonneg (le_max_right _ _) hxf
  have h3 := truncDirichletForm_negPart_nonpos hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff ρ w
  rw [h1] at hvar
  have hint_le : ∫ x, (v x) ^ 2 ≤ 0 := by
    have : lam * (∫ x, (v x) ^ 2) ≤ 0 := by linarith
    nlinarith
  filter_upwards [ae_nonneg_of_integral_negPart_sq_nonpos hw_L2 hint_le, hw_ae] with x hx heq
  rwa [← heq]

/-- Beurling–Deny positivity for the resolvent of $S_\rho$. -/
lemma killedTruncSemigroup_resolvent_nonneg (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ x, 0 ≤ (killedTruncSemigroup hsys hρ).resolvent lam f x := by
  let S := killedTruncSemigroup hsys hρ
  have hres := S.resolvent_mem_formDomain_and_bilinearForm hlam f
  have hP_dom : S.resolvent lam f ∈ (jumpContractionSemigroup hsys).formDomain :=
    (killedTruncSemigroup_formDomain_eq hsys hρ _).mp hres.1
  obtain ⟨w, hw_L2, hw_dom, hw_ae, _⟩ :=
    hsys.exists_mem_dirichletDomain_of_mem_formDomain hP_dom
  have hw_eq : S.resolvent lam f = hw_L2.toLp w :=
    Lp.ext (hw_ae.symm.trans (MemLp.coeFn_toLp hw_L2).symm)
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-w x) 0
  have hv_L2 : MemLp v 2 volume :=
    memLp_two_comp_normalContraction isNormalContraction_negPart hw_L2
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff isNormalContraction_negPart hw_dom
  have hv_S : hv_L2.toLp v ∈ S.formDomain :=
    (killedTruncSemigroup_formDomain_eq hsys hρ _).mpr
      (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
  have hvar := hres.2 hv_S
  rw [hw_eq, killedTruncSemigroup_bilinearForm_eq hsys hρ hv_L2 hw_L2 hv_dom hw_dom] at hvar
  have h1 : ⟪hv_L2.toLp v, hw_L2.toLp w⟫ = -∫ x, (v x) ^ 2 := by
    rw [L2_inner_eq_integral, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hw_L2] with x hxv hxw
    rw [hxv, hxw]; dsimp only [v]
    rcases le_total (w x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_right (neg_nonpos.mpr h)]; ring
  have h2 : 0 ≤ ⟪hv_L2.toLp v, f⟫ := by
    rw [L2_inner_eq_integral]
    refine integral_nonneg_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, hf] with x hxv hxf
    rw [hxv]; exact mul_nonneg (le_max_right _ _) hxf
  have h3 := truncDirichletForm_negPart_nonpos hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff ρ w
  have h4 : ⟪hv_L2.toLp v, tailMulOp hsys.admissible hρ (hw_L2.toLp w)⟫ ≤ 0 := by
    rw [inner_tailMulOp]
    obtain ⟨_, _, _, _, _, hrate, _⟩ := exists_tailJump_bounds hsys.admissible hρ
    refine integral_nonpos_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hw_L2] with x hxv hxw
    rw [hxv, hxw]; dsimp only [v]
    refine mul_nonpos_of_nonneg_of_nonpos (hrate x).1 ?_
    rcases le_total (w x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]; nlinarith
    · rw [max_eq_right (neg_nonpos.mpr h)]; simp
  rw [h1] at hvar
  have hint_le : ∫ x, (v x) ^ 2 ≤ 0 := by
    have : lam * (∫ x, (v x) ^ 2) ≤ 0 := by linarith
    nlinarith
  filter_upwards [ae_nonneg_of_integral_negPart_sq_nonpos hw_L2 hint_le, hw_ae] with x hx heq
  rwa [← heq]

/-- Beurling–Deny order comparison $R_\lambda^{S_\rho} f \le R_\lambda^{Q_\rho} f$ a.e. for
$f \ge 0$. -/
lemma killedTruncSemigroup_resolvent_le_truncSemigroup_resolvent
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ x, (killedTruncSemigroup hsys hρ).resolvent lam f x ≤
      (truncSemigroup hsys hρ).resolvent lam f x := by
  let Q := truncSemigroup hsys hρ
  let S := killedTruncSemigroup hsys hρ
  have hresQ := Q.resolvent_mem_formDomain_and_bilinearForm hlam f
  have hresS := S.resolvent_mem_formDomain_and_bilinearForm hlam f
  have hS_nn := killedTruncSemigroup_resolvent_nonneg hsys hρ hlam hf
  obtain ⟨wQ, hwQ_L2, hwQ_dom, hwQ_ae, _⟩ := hsys.exists_mem_dirichletDomain_of_mem_formDomain
    ((truncSemigroup_formDomain_eq hsys hρ _).mp hresQ.1)
  obtain ⟨wS, hwS_L2, hwS_dom, hwS_ae, _⟩ := hsys.exists_mem_dirichletDomain_of_mem_formDomain
    ((killedTruncSemigroup_formDomain_eq hsys hρ _).mp hresS.1)
  have hwQ_eq : Q.resolvent lam f = hwQ_L2.toLp wQ :=
    Lp.ext (hwQ_ae.symm.trans (MemLp.coeFn_toLp hwQ_L2).symm)
  have hwS_eq : S.resolvent lam f = hwS_L2.toLp wS :=
    Lp.ext (hwS_ae.symm.trans (MemLp.coeFn_toLp hwS_L2).symm)
  let dw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ wQ x - wS x
  have hdw_L2 : MemLp dw 2 volume := hwQ_L2.sub hwS_L2
  have hdw_dom : dw ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_aronsonDirichletDom_sub hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hwQ_dom hwS_dom
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-dw x) 0
  have hv_L2 : MemLp v 2 volume :=
    memLp_two_comp_normalContraction isNormalContraction_negPart hdw_L2
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff isNormalContraction_negPart hdw_dom
  have hv_P := (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
  have hvarQ := hresQ.2 ((truncSemigroup_formDomain_eq hsys hρ _).mpr hv_P)
  have hvarS := hresS.2 ((killedTruncSemigroup_formDomain_eq hsys hρ _).mpr hv_P)
  rw [hwQ_eq, truncSemigroup_bilinearForm_eq hsys hρ hv_L2 hwQ_L2 hv_dom hwQ_dom] at hvarQ
  rw [hwS_eq, killedTruncSemigroup_bilinearForm_eq hsys hρ hv_L2 hwS_L2 hv_dom hwS_dom] at hvarS
  have hdiff_form :
      truncDirichletForm β α ψ κ ρ v wQ - truncDirichletForm β α ψ κ ρ v wS =
      truncDirichletForm β α ψ κ ρ v dw := by
    have hψ := hsys.admissible.hasTemperingProfile
    have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
    have hint_tr : ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ},
        u₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        u₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2) * aronsonTruncJK β α ψ κ ρ q.1 q.2)
          (volume.prod volume) := fun {u₁ u₂} hu₁ hu₂ ↦ by
      have hfull : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
          (volume.prod volume) := by
        simpa only [univ_prod_univ, integrableOn_univ] using
          integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ_has hu₁ hu₂
      have hsm : AEStronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (u₁ q.1 - u₁ q.2) * (u₂ q.1 - u₂ q.2) * aronsonTruncJK β α ψ κ ρ q.1 q.2)
          (volume.prod volume) :=
        ((((hu₁.1.comp measurable_fst).sub (hu₁.1.comp measurable_snd)).mul
          ((hu₂.1.comp measurable_fst).sub (hu₂.1.comp measurable_snd))).mul
          (measurable_uncurry_truncJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
      refine hfull.norm.mono' hsm (ae_of_all _ fun q ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (aronsonTruncJK_nonneg hψ hκ_has ρ q.1 q.2),
        abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)]
      exact mul_le_mul_of_nonneg_left (truncJumpKernel_le hψ hκ_has ρ q.1 q.2) (by positivity)
    have h1 := hint_tr hv_dom hwQ_dom
    have h2 := hint_tr hv_dom hwS_dom
    have h3 := hint_tr hv_dom hdw_dom
    simp only [truncDirichletForm_def]
    rw [← integral_prod _ h1, ← integral_prod _ h2, ← integral_prod _ h3,
      ← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only [dw]; ring)
  have hsub_var : lam * (⟪hv_L2.toLp v, hwQ_L2.toLp wQ⟫ - ⟪hv_L2.toLp v, hwS_L2.toLp wS⟫) +
      (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ v dw =
      ⟪hv_L2.toLp v, tailMulOp hsys.admissible hρ (hwS_L2.toLp wS)⟫ := by
    linarith [hvarQ, hvarS, hdiff_form]
  have h1 : ⟪hv_L2.toLp v, hwQ_L2.toLp wQ⟫ - ⟪hv_L2.toLp v, hwS_L2.toLp wS⟫ =
      -∫ x, (v x) ^ 2 := by
    rw [← inner_sub_right, L2_inner_eq_integral, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, Lp.coeFn_sub (hwQ_L2.toLp wQ) (hwS_L2.toLp wS),
      MemLp.coeFn_toLp hwQ_L2, MemLp.coeFn_toLp hwS_L2] with x hxv hsub hxwQ hxwS
    rw [hxv, hsub, Pi.sub_apply, hxwQ, hxwS]
    change max (-(dw x)) 0 * dw x = -(max (-(dw x)) 0) ^ 2
    rcases le_total (dw x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_right (neg_nonpos.mpr h)]; ring
  have h2 : 0 ≤ ⟪hv_L2.toLp v, tailMulOp hsys.admissible hρ (hwS_L2.toLp wS)⟫ := by
    rw [inner_tailMulOp]
    obtain ⟨_, _, _, _, _, hrate, _⟩ := exists_tailJump_bounds hsys.admissible hρ
    refine integral_nonneg_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hwS_L2, hwS_ae, hS_nn]
      with x hxv hxwS hae hnn
    rw [hxv, hxwS, hae]
    exact mul_nonneg (hrate x).1 (mul_nonneg (le_max_right _ _) hnn)
  have h3 := truncDirichletForm_negPart_nonpos hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff ρ dw
  rw [h1] at hsub_var
  have hint_le : ∫ x, (v x) ^ 2 ≤ 0 := by
    have : lam * (∫ x, (v x) ^ 2) ≤ 0 := by linarith
    nlinarith
  filter_upwards [ae_nonneg_of_integral_negPart_sq_nonpos hdw_L2 hint_le, hwQ_ae, hwS_ae]
    with x hx heQ heS
  dsimp only [dw] at hx
  linarith

/-- Beurling–Deny sub-Markovianity for the resolvent of $Q_\rho$: if $f \le M$ a.e. ($M \ge 0$),
then $\lambda R_\lambda^{Q_\rho} f \le M$ a.e. -/
lemma truncSemigroup_resolvent_le_const (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ lam M : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, f x ≤ M) :
    ∀ᵐ x, lam * (truncSemigroup hsys hρ).resolvent lam f x ≤ M := by
  let Q := truncSemigroup hsys hρ
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hneg : ∀ᵐ x, 0 ≤ (-f) x := by
      filter_upwards [Lp.coeFn_neg f, hf] with x h1 h2
      rw [h1, Pi.neg_apply]; linarith
    have hres_nn := truncSemigroup_resolvent_nonneg hsys hρ hlam hneg
    have hres_neg : Q.resolvent lam (-f) = -(Q.resolvent lam f) := by
      simp only [SymmetricContractionSemigroup.resolvent_def, map_neg, smul_neg, integral_neg]
    rw [hres_neg] at hres_nn
    filter_upwards [hres_nn, Lp.coeFn_neg (Q.resolvent lam f)] with x h1 h2
    rw [h2, Pi.neg_apply] at h1
    nlinarith
  · let c : ℝ := M / lam
    have hc_pos : 0 < c := div_pos hM_pos hlam
    have hres := Q.resolvent_mem_formDomain_and_bilinearForm hlam f
    obtain ⟨w, hw_L2, hw_dom, hw_ae, _⟩ := hsys.exists_mem_dirichletDomain_of_mem_formDomain
      ((truncSemigroup_formDomain_eq hsys hρ _).mp hres.1)
    have hw_eq : Q.resolvent lam f = hw_L2.toLp w :=
      Lp.ext (hw_ae.symm.trans (MemLp.coeFn_toLp hw_L2).symm)
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (w x - c) 0
    have hv_L2 : MemLp v 2 volume :=
      memLp_two_comp_normalContraction (isNormalContraction_excess hc_pos.le) hw_L2
    have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_nonlocalEuclideanDirichletDomain_comp hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff (isNormalContraction_excess hc_pos.le) hw_dom
    have hv_Q : hv_L2.toLp v ∈ Q.formDomain :=
      (truncSemigroup_formDomain_eq hsys hρ _).mpr
        (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
    have hv_L1 : Integrable v volume := by
      have hw_sq : Integrable (fun x ↦ (w x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq hw_L2.aestronglyMeasurable).mp hw_L2
      refine (hw_sq.div_const c).mono' hv_L2.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_total (w x) c with h | h
      · rw [max_eq_right (sub_nonpos.mpr h)]
        exact div_nonneg (sq_nonneg _) hc_pos.le
      · rw [max_eq_left (sub_nonneg.mpr h), le_div_iff₀ hc_pos]
        nlinarith
    have hvar := hres.2 hv_Q
    rw [hw_eq, truncSemigroup_bilinearForm_eq hsys hρ hv_L2 hw_L2 hv_dom hw_dom] at hvar
    have hvw_int : Integrable (fun x ↦ v x * w x) volume := hv_L2.integrable_mul hw_L2
    have hvf_int : Integrable (fun x ↦ v x * f x) volume := hv_L2.integrable_mul (Lp.memLp f)
    have h1 : lam * ⟪hv_L2.toLp v, hw_L2.toLp w⟫ - ∫ x, v x * M =
        lam * ∫ x, (v x) ^ 2 := by
      have hinner : ⟪hv_L2.toLp v, hw_L2.toLp w⟫ = ∫ x, v x * w x := by
        rw [L2_inner_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hw_L2] with x hxv hxw
        rw [hxv, hxw]
      rw [hinner, ← integral_const_mul,
        ← integral_sub (hvw_int.const_mul lam) (hv_L1.mul_const M), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hlam_c : lam * c = M := mul_div_cancel₀ M hlam.ne'
      dsimp only [v]
      rcases le_total (w x) c with h | h
      · rw [max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h)]; linear_combination (w x - c) * hlam_c
    have h2 : ⟪hv_L2.toLp v, f⟫ - ∫ x, v x * M ≤ 0 := by
      have hinner : ⟪hv_L2.toLp v, f⟫ = ∫ x, v x * f x := by
        rw [L2_inner_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hv_L2] with x hxv
        rw [hxv]
      rw [hinner, ← integral_sub hvf_int (hv_L1.mul_const M)]
      refine integral_nonpos_of_ae ?_
      filter_upwards [hf] with x hfx
      have : v x * f x - v x * M = v x * (f x - M) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr hfx)
    have h3 := truncDirichletForm_excess_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff ρ c w
    have hint_le : ∫ x, (v x) ^ 2 ≤ 0 := by
      have : lam * ∫ x, (v x) ^ 2 ≤ 0 := by linarith
      nlinarith
    have hint_v2 : Integrable (fun x ↦ (v x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hv_L2.aestronglyMeasurable).mp hv_L2
    have h0 : ∫ x, (v x) ^ 2 = 0 := le_antisymm hint_le (integral_nonneg fun x ↦ sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint_v2).mp h0
    filter_upwards [hae, hw_ae] with x hx heq
    have hmax : max (w x - c) 0 = 0 := sq_eq_zero_iff.mp hx
    have hwc : w x ≤ c := by linarith [le_max_left (w x - c) 0]
    rw [← heq]
    have hmul := mul_le_mul_of_nonneg_left hwc hlam.le
    rwa [mul_div_cancel₀ M hlam.ne'] at hmul

end BeurlingDenyResolvent

/-! ### 2. Post–Widder Transfer, $L^1$-Contractivity, and Meyer Comparison -/

section PostWidderAndMeyer

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma L2_ae_nonneg_of_tendsto
    {useq : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hlim : Tendsto useq atTop (nhds u))
    (hnn : ∀ k, ∀ᵐ x, 0 ≤ useq k x) :
    ∀ᵐ x, 0 ≤ u x := by
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-u x) 0
  have hv_L2 : MemLp v 2 volume :=
    memLp_two_comp_normalContraction isNormalContraction_negPart (Lp.memLp u)
  have hinner_lim :
      Tendsto (fun k ↦ ⟪hv_L2.toLp v, useq k⟫) atTop (nhds ⟪hv_L2.toLp v, u⟫) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) hlim
  have hinner_nn : ∀ k, 0 ≤ ⟪hv_L2.toLp v, useq k⟫ := fun k ↦ by
    rw [L2_inner_eq_integral]
    refine integral_nonneg_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2, hnn k] with x hxv hxk
    rw [hxv]; exact mul_nonneg (le_max_right _ _) hxk
  have hlim_nn : 0 ≤ ⟪hv_L2.toLp v, u⟫ :=
    ge_of_tendsto hinner_lim (Eventually.of_forall hinner_nn)
  have heq : ⟪hv_L2.toLp v, u⟫ = -∫ x, (v x) ^ 2 := by
    rw [L2_inner_eq_integral, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv_L2] with x hxv
    rw [hxv]; dsimp only [v]
    rcases le_total (u x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_right (neg_nonpos.mpr h)]; ring
  exact ae_nonneg_of_integral_negPart_sq_nonpos (Lp.memLp u) (by linarith)

private lemma L2_ae_le_const_of_tendsto {M : ℝ} (hM : 0 ≤ M)
    {useq : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hlim : Tendsto useq atTop (nhds u))
    (hle : ∀ k, ∀ᵐ x, useq k x ≤ M) :
    ∀ᵐ x, u x ≤ M := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hnn := L2_ae_nonneg_of_tendsto hlim.neg fun k ↦ by
      filter_upwards [Lp.coeFn_neg (useq k), hle k] with x h1 h2
      rw [h1, Pi.neg_apply]; linarith
    filter_upwards [hnn, Lp.coeFn_neg u] with x h1 h2
    rw [h2, Pi.neg_apply] at h1; linarith
  · let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (u x - M) 0
    have hv_L2 : MemLp v 2 volume :=
      memLp_two_comp_normalContraction (isNormalContraction_excess hM_pos.le) (Lp.memLp u)
    have hv_L1 : Integrable v volume := by
      have hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
      refine (hu_sq.div_const M).mono' hv_L2.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_total (u x) M with h | h
      · rw [max_eq_right (sub_nonpos.mpr h)]
        exact div_nonneg (sq_nonneg _) hM_pos.le
      · rw [max_eq_left (sub_nonneg.mpr h), le_div_iff₀ hM_pos]
        nlinarith
    have hinner_lim :
        Tendsto (fun k ↦ ⟪hv_L2.toLp v, useq k⟫) atTop (nhds ⟪hv_L2.toLp v, u⟫) :=
      tendsto_const_nhds.inner (𝕜 := ℝ) hlim
    have hinner_le : ∀ k, ⟪hv_L2.toLp v, useq k⟫ ≤ ∫ x, v x * M := fun k ↦ by
      rw [L2_inner_eq_integral]
      refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
        (hv_L1.mul_const M) ?_
      filter_upwards [MemLp.coeFn_toLp hv_L2, hle k] with x hxv hxk
      rw [hxv]; exact mul_le_mul_of_nonneg_left hxk (le_max_right _ _)
    have hlim_le : ⟪hv_L2.toLp v, u⟫ ≤ ∫ x, v x * M :=
      le_of_tendsto hinner_lim (Eventually.of_forall hinner_le)
    have hinner_eq : ⟪hv_L2.toLp v, u⟫ = ∫ x, v x * u x := by
      rw [L2_inner_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hv_L2] with x hxv; rw [hxv]
    have hsq_le : ∫ x, (v x) ^ 2 ≤ 0 := by
      have hrew : ∫ x, (v x) ^ 2 = ∫ x, (v x * u x - v x * M) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [v]
        rcases le_total (u x) M with h | h
        · rw [max_eq_right (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left (sub_nonneg.mpr h)]; ring
      have hvu_int : Integrable (fun x ↦ v x * u x) volume := hv_L2.integrable_mul (Lp.memLp u)
      rw [hrew, integral_sub hvu_int (hv_L1.mul_const M)]
      linarith
    have hint_v2 : Integrable (fun x ↦ (v x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hv_L2.aestronglyMeasurable).mp hv_L2
    have h0 : ∫ x, (v x) ^ 2 = 0 := le_antisymm hsq_le (integral_nonneg fun x ↦ sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint_v2).mp h0
    filter_upwards [hae] with x hx
    have hmax : max (u x - M) 0 = 0 := sq_eq_zero_iff.mp hx
    linarith [le_max_left (u x - M) 0]

private lemma tendsto_postWidder_contraction
    (T : SymmetricContractionSemigroup (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun k : ℕ ↦
      ((((k + 1 : ℝ) / t) • opResolventCLM (U := T.op) (ω := 0) (lam := (k + 1 : ℝ) / t)
        (by positivity)
        (fun {s} hs ↦ by simpa only [zero_mul, Real.exp_zero] using T.opNorm_le_one hs)
        T.continuousOn_orbit) ^ (k + 1)) u)
      atTop (nhds (T.op t u)) := by
  have h := tendsto_postWidder_shifted (U := T.op) (ω := 0) le_rfl
    (fun hs ht' ↦ T.op_add hs ht')
    (fun hs ↦ by simpa only [zero_mul, Real.exp_zero] using T.opNorm_le_one hs)
    T.continuousOn_orbit ht u (N₀ := 1) (by norm_num) le_rfl
  simpa only [Nat.cast_one] using h

/-- Positivity preservation for $Q_\rho(t)$ ($t \ge 0$). -/
theorem truncSemigroup_nonneg_ae (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ x, 0 ≤ (truncSemigroup hsys hρ).op t f x := by
  let Q := truncSemigroup hsys hρ
  rcases ht.eq_or_lt with rfl | ht_pos
  · change ∀ᵐ x, 0 ≤ Q.op 0 f x
    simpa only [Q.op_zero, ContinuousLinearMap.id_apply] using hf
  · refine L2_ae_nonneg_of_tendsto (tendsto_postWidder_contraction Q ht_pos f) fun k ↦ ?_
    let lam : ℝ := (k + 1 : ℝ) / t
    have hlam : 0 < lam := by positivity
    let A := lam • opResolventCLM (U := Q.op) (ω := 0) (lam := lam) hlam
      (fun {s} hs ↦ by simpa only [zero_mul, Real.exp_zero] using Q.opNorm_le_one hs)
      Q.continuousOn_orbit
    have hA_nn : ∀ {g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ g x) → ∀ᵐ x, 0 ≤ (A g) x := fun {g} hg ↦ by
      have hres := truncSemigroup_resolvent_nonneg hsys hρ hlam hg
      have hA_eq : A g = lam • Q.resolvent lam g := by
        dsimp only [A]
        rw [smul_apply, opResolventCLM_apply]
        rfl
      rw [hA_eq]
      filter_upwards [Lp.coeFn_smul lam (Q.resolvent lam g), hres] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hlam.le h2
    have hpow : ∀ m : ℕ, ∀ᵐ x, 0 ≤ ((A ^ m) f) x := by
      intro m
      induction m with
      | zero => exact hf
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hA_nn ihm
    exact hpow (k + 1)

/-- Positivity preservation for $S_\rho(t)$ ($t \ge 0$). -/
theorem killedTruncSemigroup_nonneg_ae (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ x, 0 ≤ (killedTruncSemigroup hsys hρ).op t f x := by
  let S := killedTruncSemigroup hsys hρ
  rcases ht.eq_or_lt with rfl | ht_pos
  · change ∀ᵐ x, 0 ≤ S.op 0 f x
    simpa only [S.op_zero, ContinuousLinearMap.id_apply] using hf
  · refine L2_ae_nonneg_of_tendsto (tendsto_postWidder_contraction S ht_pos f) fun k ↦ ?_
    let lam : ℝ := (k + 1 : ℝ) / t
    have hlam : 0 < lam := by positivity
    let A := lam • opResolventCLM (U := S.op) (ω := 0) (lam := lam) hlam
      (fun {s} hs ↦ by simpa only [zero_mul, Real.exp_zero] using S.opNorm_le_one hs)
      S.continuousOn_orbit
    have hA_nn : ∀ {g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ g x) → ∀ᵐ x, 0 ≤ (A g) x := fun {g} hg ↦ by
      have hres := killedTruncSemigroup_resolvent_nonneg hsys hρ hlam hg
      have hA_eq : A g = lam • S.resolvent lam g := by
        dsimp only [A]
        rw [smul_apply, opResolventCLM_apply]
        rfl
      rw [hA_eq]
      filter_upwards [Lp.coeFn_smul lam (S.resolvent lam g), hres] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hlam.le h2
    have hpow : ∀ m : ℕ, ∀ᵐ x, 0 ≤ ((A ^ m) f) x := by
      intro m
      induction m with
      | zero => exact hf
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hA_nn ihm
    exact hpow (k + 1)

/-- Order comparison $S_\rho(t) f \le Q_\rho(t) f$ a.e. for $f \ge 0$ and $t \ge 0$. -/
theorem killedTruncSemigroup_le_truncSemigroup_ae (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ x, (killedTruncSemigroup hsys hρ).op t f x ≤ (truncSemigroup hsys hρ).op t f x := by
  let Q := truncSemigroup hsys hρ
  let S := killedTruncSemigroup hsys hρ
  rcases ht.eq_or_lt with rfl | ht_pos
  · change ∀ᵐ x, S.op 0 f x ≤ Q.op 0 f x
    rw [S.op_zero, Q.op_zero]
    exact ae_of_all _ fun _ ↦ le_rfl
  · have hlim := (tendsto_postWidder_contraction Q ht_pos f).sub
      (tendsto_postWidder_contraction S ht_pos f)
    have hnn := L2_ae_nonneg_of_tendsto hlim fun k ↦ by
      let lam : ℝ := (k + 1 : ℝ) / t
      have hlam : 0 < lam := by positivity
      let AQ := lam • opResolventCLM (U := Q.op) (ω := 0) (lam := lam) hlam
        (fun {s} hs ↦ by simpa only [zero_mul, Real.exp_zero] using Q.opNorm_le_one hs)
        Q.continuousOn_orbit
      let AS := lam • opResolventCLM (U := S.op) (ω := 0) (lam := lam) hlam
        (fun {s} hs ↦ by simpa only [zero_mul, Real.exp_zero] using S.opNorm_le_one hs)
        S.continuousOn_orbit
      have hAQ_nn : ∀ {g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
          (∀ᵐ x, 0 ≤ g x) → ∀ᵐ x, 0 ≤ (AQ g) x := fun {g} hg ↦ by
        have hres := truncSemigroup_resolvent_nonneg hsys hρ hlam hg
        have hEq : AQ g = lam • Q.resolvent lam g := by
          dsimp only [AQ]; rw [smul_apply, opResolventCLM_apply]; rfl
        rw [hEq]
        filter_upwards [Lp.coeFn_smul lam (Q.resolvent lam g), hres] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hlam.le h2
      have hAS_mono : ∀ {g₁ g₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
          (∀ᵐ x, g₁ x ≤ g₂ x) → ∀ᵐ x, (AS g₁) x ≤ (AS g₂) x :=
        fun {g₁ g₂} hle ↦ by
        have hdiff : ∀ᵐ x, 0 ≤ (g₂ - g₁) x := by
          filter_upwards [Lp.coeFn_sub g₂ g₁, hle] with x h1 h2
          rw [h1, Pi.sub_apply]; linarith
        have hres := killedTruncSemigroup_resolvent_nonneg hsys hρ hlam hdiff
        have hEq : AS g₂ - AS g₁ = lam • S.resolvent lam (g₂ - g₁) := by
          dsimp only [AS]
          rw [← map_sub, smul_apply, opResolventCLM_apply]; rfl
        filter_upwards [Lp.coeFn_sub (AS g₂) (AS g₁),
          Lp.coeFn_smul lam (S.resolvent lam (g₂ - g₁)), hres] with x h1 h2 h3
        have h4 : (AS g₂ - AS g₁) x = lam * S.resolvent lam (g₂ - g₁) x := by
          rw [hEq, h2, Pi.smul_apply, smul_eq_mul]
        rw [h1, Pi.sub_apply] at h4
        nlinarith
      have hAS_le_AQ : ∀ {g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
          (∀ᵐ x, 0 ≤ g x) → ∀ᵐ x, (AS g) x ≤ (AQ g) x := fun {g} hg ↦ by
        have hres := killedTruncSemigroup_resolvent_le_truncSemigroup_resolvent hsys hρ hlam hg
        have hEqQ : AQ g = lam • Q.resolvent lam g := by
          dsimp only [AQ]; rw [smul_apply, opResolventCLM_apply]; rfl
        have hEqS : AS g = lam • S.resolvent lam g := by
          dsimp only [AS]; rw [smul_apply, opResolventCLM_apply]; rfl
        rw [hEqQ, hEqS]
        filter_upwards [Lp.coeFn_smul lam (S.resolvent lam g),
          Lp.coeFn_smul lam (Q.resolvent lam g), hres] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left h3 hlam.le
      have hpow : ∀ m : ℕ,
          (∀ᵐ x, 0 ≤ ((AQ ^ m) f) x) ∧ (∀ᵐ x, ((AS ^ m) f) x ≤ ((AQ ^ m) f) x) := by
        intro m
        induction m with
        | zero => exact ⟨hf, ae_of_all _ fun _ ↦ le_rfl⟩
        | succ m ihm =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          refine ⟨hAQ_nn ihm.1, ?_⟩
          filter_upwards [hAS_mono ihm.2, hAS_le_AQ ihm.1] with x h1 h2
          exact h1.trans h2
      filter_upwards [Lp.coeFn_sub ((AQ ^ (k + 1)) f) ((AS ^ (k + 1)) f),
        (hpow (k + 1)).2] with x h1 h2
      rw [h1, Pi.sub_apply]; linarith
    filter_upwards [Lp.coeFn_sub (Q.op t f) (S.op t f), hnn] with x h1 h2
    rw [h1, Pi.sub_apply] at h2; linarith

/-- Sub-Markovian constant upper bound for $Q_\rho(t)$: if $f \le M$ a.e. ($M \ge 0$), then
$Q_\rho(t) f \le M$ a.e. -/
theorem truncSemigroup_le_const_ae (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t M : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : ∀ᵐ x, f x ≤ M) :
    ∀ᵐ x, (truncSemigroup hsys hρ).op t f x ≤ M := by
  let Q := truncSemigroup hsys hρ
  rcases ht.eq_or_lt with rfl | ht_pos
  · change ∀ᵐ x, Q.op 0 f x ≤ M
    simpa only [Q.op_zero, ContinuousLinearMap.id_apply] using hf
  · refine L2_ae_le_const_of_tendsto hM (tendsto_postWidder_contraction Q ht_pos f) fun k ↦ ?_
    let lam : ℝ := (k + 1 : ℝ) / t
    have hlam : 0 < lam := by positivity
    let A := lam • opResolventCLM (U := Q.op) (ω := 0) (lam := lam) hlam
      (fun {s} hs ↦ by simpa only [zero_mul, Real.exp_zero] using Q.opNorm_le_one hs)
      Q.continuousOn_orbit
    have hA_le : ∀ {g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, g x ≤ M) → ∀ᵐ x, (A g) x ≤ M := fun {g} hg ↦ by
      have hres := truncSemigroup_resolvent_le_const hsys hρ hlam hM hg
      have hEq : A g = lam • Q.resolvent lam g := by
        dsimp only [A]; rw [smul_apply, opResolventCLM_apply]; rfl
      rw [hEq]
      filter_upwards [Lp.coeFn_smul lam (Q.resolvent lam g), hres] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]; exact h2
    have hpow : ∀ m : ℕ, ∀ᵐ x, ((A ^ m) f) x ≤ M := by
      intro m
      induction m with
      | zero => exact hf
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hA_le ihm
    exact hpow (k + 1)

/-- $L^1$-contractivity of $Q_\rho(t)$ on nonnegative $L^1 \cap L^2$ functions. -/
theorem truncSemigroup_integrable_and_integral_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x)
    (hf_L1 : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable ((truncSemigroup hsys hρ).op t f : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, (truncSemigroup hsys hρ).op t f x ≤ ∫ x, f x := by
  let Q := truncSemigroup hsys hρ
  let u := Q.op t f
  have hu_nn : ∀ᵐ x, 0 ≤ u x := truncSemigroup_nonneg_ae hsys hρ ht hf_nn
  have hC_nn : 0 ≤ ∫ x, f x := integral_nonneg_of_ae hf_nn
  have hball_le : ∀ R : ℕ,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), u x ≤ ∫ x, f x :=
    fun R ↦ by
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    have hg_m : Measurable g := measurable_const.indicator Metric.isOpen_ball.measurableSet
    have hg_L2 : MemLp g 2 volume := by
      rw [memLp_two_iff_integrable_sq hg_m.aestronglyMeasurable]
      have hsq : (fun x ↦ (g x) ^ 2) = g := by
        ext x; dsimp only [g]
        by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
        · simp [hmem]
        · simp [hmem]
      rw [hsq]
      exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const (by exact measure_ball_lt_top.ne))
    have hg_le1 : ∀ᵐ x, (hg_L2.toLp g) x ≤ 1 := by
      filter_upwards [MemLp.coeFn_toLp hg_L2] with x hx
      rw [hx]; dsimp only [g]
      by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
      · simp [hmem]
      · simp [hmem]
    have hQg_le1 := truncSemigroup_le_const_ae hsys hρ ht zero_le_one hg_le1
    have hset : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), u x =
        ⟪hg_L2.toLp g, u⟫ := by
      rw [L2_inner_eq_integral, ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hg_L2] with x hx
      rw [hx]; dsimp only [g]
      by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
      · simp [hmem]
      · simp [hmem]
    rw [hset, ← Q.symm ht, L2_inner_eq_integral]
    refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _)) hf_L1 ?_
    filter_upwards [hQg_le1, hf_nn] with x h1 h2
    nlinarith
  let w : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hw_m : Measurable w := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hw_ae : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] w :=
    (Lp.aestronglyMeasurable u).ae_eq_mk
  have hw_nn : ∀ᵐ x, 0 ≤ w x := by
    filter_upwards [hu_nn, hw_ae] with x h1 h2; rwa [← h2]
  have hlint_ball : ∀ R : ℕ,
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), ENNReal.ofReal (w x) ≤
        ENNReal.ofReal (∫ x, f x) := fun R ↦ by
    have hfin : IsFiniteMeasure
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top⟩
    have hu_int :
        IntegrableOn w (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) volume := by
      have hu_L2 : MemLp u 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))) :=
        (Lp.memLp u).restrict _
      exact (hu_L2.integrable one_le_two).congr (ae_restrict_of_ae hw_ae)
    have h1 := ofReal_integral_eq_lintegral_ofReal hu_int (ae_restrict_of_ae hw_nn)
    rw [← h1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), w x
        = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), u x :=
          setIntegral_congr_ae Metric.isOpen_ball.measurableSet (hw_ae.symm.mono fun _ h _ ↦ h)
      _ ≤ ∫ x, f x := hball_le R
  have hlint_univ : ∫⁻ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (∫ x, f x) := by
    have hsup : (fun x ↦ ENNReal.ofReal (w x)) =
        fun x ↦ ⨆ R : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator
          (ENNReal.ofReal ∘ w) x := by
      ext x
      refine le_antisymm ?_ (iSup_le fun R ↦ indicator_le_self' (fun _ _ ↦ zero_le) x)
      obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      refine le_iSup_of_le R ?_
      have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hR
      rw [indicator_of_mem hmem]; rfl
    have hmono : Monotone fun R : ℕ ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator
          (ENNReal.ofReal ∘ w) := fun R₁ R₂ hle x ↦ by
      dsimp only
      by_cases h1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₁ : ℝ)
      · have h2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₂ : ℝ) :=
          Metric.ball_subset_ball (Nat.cast_le.mpr hle) h1
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · rw [indicator_of_notMem h1]; exact zero_le
    rw [hsup, lintegral_iSup
      (fun R ↦ (ENNReal.measurable_ofReal.comp hw_m).indicator Metric.isOpen_ball.measurableSet)
      hmono]
    refine iSup_le fun R ↦ ?_
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    exact hlint_ball R
  have hw_int : Integrable w volume := by
    refine ⟨hw_m.aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ x, ‖w x‖ₑ = ∫⁻ x, ENNReal.ofReal (w x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw_nn] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [HasFiniteIntegral, heq]
    exact hlint_univ.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hw_int.congr hw_ae.symm, ?_⟩
  rw [integral_congr_ae hw_ae, integral_eq_lintegral_of_nonneg_ae hw_nn hw_m.aestronglyMeasurable]
  exact ((ENNReal.toReal_le_toReal (hlint_univ.trans_lt ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).mpr hlint_univ).trans_eq (ENNReal.toReal_ofReal hC_nn)

/-- $L^1$-contractivity of $S_\rho(t)$ on nonnegative $L^1 \cap L^2$ functions. -/
theorem killedTruncSemigroup_integrable_and_integral_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x)
    (hf_L1 : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable ((killedTruncSemigroup hsys hρ).op t f : EuclideanSpace ℝ (Fin d) → ℝ)
      volume ∧
      ∫ x, (killedTruncSemigroup hsys hρ).op t f x ≤ ∫ x, f x := by
  have hQ := truncSemigroup_integrable_and_integral_le hsys hρ ht hf_nn hf_L1
  have hS_nn := killedTruncSemigroup_nonneg_ae hsys hρ ht hf_nn
  have hS_le := killedTruncSemigroup_le_truncSemigroup_ae hsys hρ ht hf_nn
  have hS_int : Integrable
      ((killedTruncSemigroup hsys hρ).op t f : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine hQ.1.mono' (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hS_nn, hS_le] with x h1 h2
    rwa [Real.norm_of_nonneg h1]
  exact ⟨hS_int, (integral_mono_ae hS_int hQ.1 hS_le).trans hQ.2⟩

/-- Meyer's large-jump comparison inequality: for $f, g \in L^1(\mathbb{R}^d) \cap L^2$
with $f, g \ge 0$ a.e. and $t \ge 0$,
$$\langle g, P_t f \rangle \le \langle g, Q_\rho(t) f \rangle +
  t L_3 j(\rho) \left(\int f\right)\left(\int g\right).$$ -/
theorem meyer_comparison_inner_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {L₃ L₄ r₀ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ r₀ κ)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hg_nn : ∀ᵐ x, 0 ≤ g x)
    (hf_L1 : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hg_L1 : Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ⟪g, (jumpContractionSemigroup hsys).op t f⟫ ≤
      ⟪g, (truncSemigroup hsys hρ).op t f⟫ +
        t * (L₃ * stableLikeRadialProfile β d α ψ ρ) * (∫ x, f x) * (∫ x, g x) := by
  let P := jumpContractionSemigroup hsys
  let Q := truncSemigroup hsys hρ
  let S := killedTruncSemigroup hsys hρ
  let K := tailKernelOp hsys.admissible hρ
  let M : ℝ := L₃ * stableLikeRadialProfile β d α ψ ρ
  have hM_nn : 0 ≤ M := mul_nonneg hκ.L₃_pos.le
    (stableLikeRadialProfile_nonneg d α hsys.admissible.hasTemperingProfile ρ)
  have hduhamel := perturbedOp_duhamel_right P
    (V := -K) (negTailKernel_symm hsys.admissible hρ) ht f
  have hP_eq : P.op t f = S.op t f + ∫ s in Ioc 0 t, S.op (t - s) (K (P.op s f)) := by
    have hneg : ∫ s in Ioc 0 t, S.op (t - s) ((-K) (P.op s f)) =
        -(∫ s in Ioc 0 t, S.op (t - s) (K (P.op s f))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [neg_apply, map_neg]
    change S.op t f = P.op t f + ∫ s in Ioc 0 t, S.op (t - s) ((-K) (P.op s f)) at hduhamel
    rw [hneg] at hduhamel
    rw [hduhamel]; abel
  have hint_s : IntegrableOn (fun s ↦ S.op (t - s) (K (P.op s f))) (Ioc 0 t) volume := by
    have hcont : ContinuousOn (fun s ↦ S.op (t - s) (K (P.op s f))) (Icc 0 t) :=
      S.continuousOn_op_comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ sub_nonneg.mpr hs.2)
        (K.continuous.comp_continuousOn ((P.continuousOn_orbit f).mono fun s hs ↦ hs.1))
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hinner_eq : ⟪g, P.op t f⟫ =
      ⟪g, S.op t f⟫ + ∫ s in Ioc 0 t, ⟪g, S.op (t - s) (K (P.op s f))⟫ := by
    rw [hP_eq, inner_add_right]
    congr 1
    exact ((innerSL ℝ g).integral_comp_comm hint_s).symm
  have hterm1 : ⟪g, S.op t f⟫ ≤ ⟪g, Q.op t f⟫ := by
    rw [L2_inner_eq_integral, L2_inner_eq_integral]
    refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
      ((Lp.memLp _).integrable_mul (Lp.memLp _)) ?_
    filter_upwards [hg_nn, killedTruncSemigroup_le_truncSemigroup_ae hsys hρ ht hf_nn] with x h1 h2
    exact mul_le_mul_of_nonneg_left h2 h1
  have hP_pos_L1 : ∀ {s : ℝ}, 0 ≤ s →
      (∀ᵐ x, 0 ≤ P.op s f x) ∧
      Integrable (P.op s f : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, P.op s f x ≤ ∫ x, f x := fun {s} hs ↦ by
    have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
    let fpos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (f x) 0
    have hfpos_ae : fpos =ᵐ[volume] f := by
      filter_upwards [hf_nn] with x hx; exact max_eq_left hx
    have hfpos_L2 : MemLp fpos 2 volume := (Lp.memLp f).ae_eq hfpos_ae.symm
    have hfpos_L1 : Integrable fpos volume := hf_L1.congr hfpos_ae.symm
    have hPf_ae : (P.op s f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        jumpSemigroup p s fpos := by
      have h1 : f = hfpos_L2.toLp fpos :=
        Lp.ext (hfpos_ae.symm.trans (MemLp.coeFn_toLp hfpos_L2).symm)
      have h2 := coeFn_jumpSemigroupLp_toLp hp hs hfpos_L2
      change (jumpSemigroupLp hp s (hfpos_L2.toLp fpos) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] jumpSemigroup p s fpos at h2
      simpa only [P, jumpContractionSemigroup_op, h1] using h2
    have hnn_pt : ∀ x, 0 ≤ jumpSemigroup p s fpos x := fun x ↦ by
      rw [jumpSemigroup_eq_jumpSemigroupOn_univ]
      exact jumpSemigroupOn_nonneg hp hs (fun y ↦ le_max_right _ _) x
    have hPf_nn : ∀ᵐ x, 0 ≤ P.op s f x := by
      filter_upwards [hPf_ae] with x hx; rw [hx]; exact hnn_pt x
    rcases hs.eq_or_lt with rfl | hs_pos
    · refine ⟨hPf_nn, ?_, ?_⟩
      · simpa only [P.op_zero, ContinuousLinearMap.id_apply] using hf_L1
      · simp only [P.op_zero, ContinuousLinearMap.id_apply, le_rfl]
    · have hL1 := integrable_jumpSemigroupOn_and_integral_abs_le hp hs_pos hfpos_L1
      rw [← jumpSemigroup_eq_jumpSemigroupOn_univ, setIntegral_univ] at hL1
      refine ⟨hPf_nn, hL1.1.congr hPf_ae.symm, ?_⟩
      calc ∫ x, P.op s f x
          = ∫ x, jumpSemigroup p s fpos x := integral_congr_ae hPf_ae
        _ = ∫ x, |jumpSemigroup p s fpos x| :=
            integral_congr_ae (ae_of_all _ fun x ↦ (abs_of_nonneg (hnn_pt x)).symm)
        _ ≤ ∫ x, |fpos x| := hL1.2
        _ = ∫ x, f x := integral_congr_ae (by
            filter_upwards [hfpos_ae, hf_nn] with x h1 h2
            rw [h1, abs_of_nonneg h2])
  have hpt_le : ∀ s ∈ Ioc 0 t,
      ⟪g, S.op (t - s) (K (P.op s f))⟫ ≤ M * (∫ x, f x) * (∫ x, g x) := fun s hs ↦ by
    rw [← S.symm (sub_nonneg.mpr hs.2)]
    have hPf := hP_pos_L1 hs.1.le
    have hSg_nn := killedTruncSemigroup_nonneg_ae hsys hρ (sub_nonneg.mpr hs.2) hg_nn
    have hSg_L1 := killedTruncSemigroup_integrable_and_integral_le hsys hρ
      (sub_nonneg.mpr hs.2) hg_nn hg_L1
    have hK_le : ∀ x,
        tailKernelApply β α ψ κ ρ (P.op s f) x ≤ M * ∫ y, P.op s f y := fun x ↦ by
      rw [tailKernelApply_apply, ← integral_const_mul]
      refine integral_mono_ae
        (integrable_tailJumpKernel_mul_of_memLp hsys.admissible hρ (Lp.memLp _) x)
        (hPf.2.1.const_mul M) ?_
      filter_upwards [hPf.1] with y hy
      exact mul_le_mul_of_nonneg_right
        (tailJumpKernel_le_sup hsys.admissible.alpha_pos.le
          hsys.admissible.hasTemperingProfile hκ hρ x y) hy
    rw [L2_inner_eq_integral]
    calc ∫ x, S.op (t - s) g x * K (P.op s f) x
        ≤ ∫ x, S.op (t - s) g x * (M * ∫ y, P.op s f y) := by
          refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
            (hSg_L1.1.mul_const _) ?_
          filter_upwards [coeFn_tailKernelOp hsys.admissible hρ (P.op s f), hSg_nn]
            with x hx hgx
          rw [hx]
          exact mul_le_mul_of_nonneg_left (hK_le x) hgx
      _ = M * (∫ y, P.op s f y) * (∫ x, S.op (t - s) g x) := by
          rw [integral_mul_const]; ring
      _ ≤ M * (∫ y, f y) * (∫ x, g x) := by
          have h2 : 0 ≤ ∫ x, S.op (t - s) g x := integral_nonneg_of_ae hSg_nn
          have h3 : 0 ≤ ∫ x, f x := integral_nonneg_of_ae hf_nn
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPf.2.2 hM_nn) hSg_L1.2 h2
            (mul_nonneg hM_nn h3)
  have hterm2 : ∫ s in Ioc 0 t, ⟪g, S.op (t - s) (K (P.op s f))⟫ ≤
      t * M * (∫ x, f x) * (∫ x, g x) := by
    have hint_real :
        IntegrableOn (fun s ↦ ⟪g, S.op (t - s) (K (P.op s f))⟫) (Ioc 0 t) volume :=
      (innerSL ℝ g).integrable_comp hint_s
    have hconst : IntegrableOn (fun _ : ℝ ↦ M * (∫ x, f x) * (∫ x, g x)) (Ioc 0 t) volume :=
      integrableOn_const (by simp)
    calc ∫ s in Ioc 0 t, ⟪g, S.op (t - s) (K (P.op s f))⟫
        ≤ ∫ _ in Ioc 0 t, (M * (∫ x, f x) * (∫ x, g x)) :=
          setIntegral_mono_on hint_real hconst measurableSet_Ioc hpt_le
      _ = t * M * (∫ x, f x) * (∫ x, g x) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht, sub_zero]; ring
  linarith

/-- Bounded nonnegative measurable Dirichlet-domain representative of $Q_\rho(t) f$ ($t > 0$) when
$0 \le f \le M$ a.e. ($M \ge 0$). -/
theorem truncSemigroup_exists_rep (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t M : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp w 2 volume ∧
      w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (w =ᵐ[volume] (truncSemigroup hsys hρ).op t f) ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ M) := by
  let Q := truncSemigroup hsys hρ
  have hdom : Q.op t f ∈ (jumpContractionSemigroup hsys).formDomain :=
    (truncSemigroup_formDomain_eq hsys hρ _).mp (Q.hasDerivAt_inner_self f ht).1
  obtain ⟨w₀, hw₀_L2, hw₀_dom, hw₀_ae, _⟩ :=
    hsys.exists_mem_dirichletDomain_of_mem_formDomain hdom
  let φ : ℝ → ℝ := fun a ↦ min (max a 0) M
  have hφ : IsNormalContraction φ := by
    rw [isNormalContraction_iff_abs_sub_le]
    refine ⟨by simp [φ, hM], fun a b ↦ ?_⟩
    dsimp only [φ]
    have hmin_eq : ∀ u : ℝ, min u M = M - max (M - u) 0 := fun u ↦ by
      rcases le_total u M with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
    rw [hmin_eq, hmin_eq]
    have h2 : |(M - max (M - max a 0) 0) - (M - max (M - max b 0) 0)| =
        |max (M - max b 0) 0 - max (M - max a 0) 0| := by ring_nf
    rw [h2]
    exact ((abs_max_zero_sub_le (M - max b 0) (M - max a 0)).trans_eq
      (by rw [show (M - max b 0) - (M - max a 0) = max a 0 - max b 0 by ring])).trans
      (abs_max_zero_sub_le a b)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ w₀
  have hw_L2 : MemLp w 2 volume := memLp_two_comp_normalContraction hφ hw₀_L2
  have hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hφ hw₀_dom
  have hQ_nn := truncSemigroup_nonneg_ae hsys hρ ht.le hf_nn
  have hQ_le := truncSemigroup_le_const_ae hsys hρ ht.le hM hf_le
  have hw_ae : w =ᵐ[volume] Q.op t f := by
    filter_upwards [hw₀_ae, hQ_nn, hQ_le] with x h1 h2 h3
    dsimp only [w, Function.comp_def, φ]
    rw [h1, max_eq_left h2, min_eq_left h3]
  refine ⟨w, hw_L2, hw_dom, hw_ae, fun x ↦ ?_⟩
  exact ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩

/-- Positive-time derivative of $s \mapsto \langle v, Q_\rho(s) f \rangle$ against any test function
$v \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$. -/
theorem truncSemigroup_hasDerivAt_inner (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_L2 : MemLp v 2 volume) (hw_L2 : MemLp w 2 volume)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_ae : w =ᵐ[volume] (truncSemigroup hsys hρ).op t f) :
    HasDerivAt (fun s ↦ ⟪hv_L2.toLp v, (truncSemigroup hsys hρ).op s f⟫)
      (-(1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ v w) t := by
  let Q := truncSemigroup hsys hρ
  have hv_Q : hv_L2.toLp v ∈ Q.formDomain :=
    (truncSemigroup_formDomain_eq hsys hρ _).mpr
      (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
  have hd := Q.hasDerivAt_inner f hv_Q ht
  have hw_eq : Q.op t f = hw_L2.toLp w :=
    Lp.ext (hw_ae.symm.trans (MemLp.coeFn_toLp hw_L2).symm)
  rw [hw_eq, truncSemigroup_bilinearForm_eq hsys hρ hv_L2 hw_L2 hv_dom hw_dom] at hd
  simpa only [neg_mul] using hd

end PostWidderAndMeyer

end ProbabilityTheory
