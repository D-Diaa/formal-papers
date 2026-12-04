module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainForm

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Elliptic Comparison Principle and Survival-Probability Barrier Comparison

Establishes the (under standard Lean axioms) elliptic comparison principle and variational
survival-probability barrier
comparison toolkit for symmetric pure-jump Hunt heat-kernel systems on regular Euclidean open sets:

1. **Zero-energy vanishing and elliptic comparison** (`dirichletForm_eq_zero_imp_ae_zero`,
   `elliptic_comparison_of_hasLocalInwardTranslation`) on any bounded open set `W` satisfying
   `HasLocalInwardTranslation W`.
2. **Semigroup time-average variational identities and pointwise barrier comparison**
   (`timeAvgKilled`, `timeAvgKilled_variational_eq`, `timeAvgKilled_upper_variational_le`,
   `timeAvgKilled_lower_variational_ge`, `survivalProb_le_of_barrier`, `survivalProb_ge_of_barrier`)
   together with pointwise lower-semicontinuity / continuity upgrades for `survivalProb`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Zero-Energy Vanishing and Elliptic Comparison Principle -/

section EllipticComparison

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Nonpositivity $\mathcal{E}_{\mathbb{R}^d}(u^+, u^-) \le 0$ for any
$u \in \mathcal{F}(\mathbb{R}^d)$. -/
theorem nonlocalEuclideanDirichletForm_posPart_negPart_nonpos
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ max (u x) 0) (fun x ↦ max (-u x) 0) ≤ 0 := by
  have hup : (fun x ↦ max (u x) 0) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hψ hκ isNormalContraction_posPart hu
  have hun : (fun x ↦ max (-u x) 0) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hψ hκ isNormalContraction_negPart hu
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hup hun]
  have horth : ∀ r : ℝ, max r 0 * max (-r) 0 = 0 := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_right (neg_nonpos.mpr hr), mul_zero]
    · rw [max_eq_right hr, zero_mul]
  have hle : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (max (u q.1) 0 - max (u q.2) 0) * (max (-u q.1) 0 - max (-u q.2) 0) *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ≤ 0 := fun q ↦ by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)
    have h1 := horth (u q.1)
    have h2 := horth (u q.2)
    have h3 : 0 ≤ max (u q.1) 0 * max (-u q.2) 0 + max (u q.2) 0 * max (-u q.1) 0 := by positivity
    linarith [show (max (u q.1) 0 - max (u q.2) 0) * (max (-u q.1) 0 - max (-u q.2) 0) =
      (max (u q.1) 0 * max (-u q.1) 0 + max (u q.2) 0 * max (-u q.2) 0) -
        (max (u q.1) 0 * max (-u q.2) 0 + max (u q.2) 0 * max (-u q.1) 0) by ring]
  exact integral_nonpos hle

/-- If $u \in \mathcal{F}(\mathbb{R}^d)$ vanishes a.e. outside a ball $B(0, R)$ and has zero
nonlocal jump energy $\mathcal{E}_{\mathbb{R}^d}(u, u) = 0$, then $u = 0$ a.e. on $\mathbb{R}^d$. -/
theorem dirichletForm_eq_zero_imp_ae_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {R : ℝ} (hu_zero : ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R → u x = 0)
    (hE : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u = 0) :
    u =ᵐ[volume] 0 := by
  have hψ := hadm.hasTemperingProfile
  have hκ := hadm.hasEllipticHolderJumpCoeff
  have hint : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
    simpa [Set.univ_prod_univ, integrableOn_univ] using hu.2
  have hnn : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume]
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)
  have hint_zero : ∫ q, (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) = 0 := by
    have h1 := nonlocalEuclideanDirichletForm_self_eq_integral_prod hu
    simp only [Set.univ_prod_univ, Measure.restrict_univ] at h1
    linarith
  have hae_prod : ∀ᵐ q ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint_zero
  -- Map via the volume-preserving shear `(x, h) ↦ (x, x + h)` via Tonelli and translation.
  have hae_shift : ∀ᵐ q ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
      (u q.1 - u (q.1 + q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 (q.1 + q.2) = 0 := by
    let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {q | (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≠ 0}
    let T : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {q | (u q.1 - u (q.1 + q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 (q.1 + q.2) ≠ 0}
    have hS_meas : MeasurableSet S :=
      (measurableSet_eq_fun
        (((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).pow_const 2 |>.mul
          (measurable_uncurry_stableLikeJumpKernel hψ hκ))
        measurable_const).compl
    have hT_meas : MeasurableSet T :=
      (measurableSet_eq_fun
        (((hu.1.comp measurable_fst).sub
          (hu.1.comp (measurable_fst.add measurable_snd))).pow_const 2 |>.mul
          ((measurable_uncurry_stableLikeJumpKernel hψ hκ).comp
            (measurable_fst.prodMk (measurable_fst.add measurable_snd))))
        measurable_const).compl
    have hS0 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) S = 0 :=
      ae_iff.mp hae_prod
    have hT0 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) T = 0 := by
      rw [Measure.prod_apply hT_meas]
      have hsec : ∀ x : EuclideanSpace ℝ (Fin d),
          (volume : Measure (EuclideanSpace ℝ (Fin d))) (Prod.mk x ⁻¹' T) =
            volume (Prod.mk x ⁻¹' S) := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' T = (fun h ↦ x + h) ⁻¹' (Prod.mk x ⁻¹' S) := rfl
        rw [hpre]
        exact (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x)
          |>.measure_preimage (hS_meas.preimage measurable_prodMk_left).nullMeasurableSet
      simp_rw [hsec]
      rw [← Measure.prod_apply hS_meas, hS0]
    exact ae_iff.mpr hT0
  have hA_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)).Nonempty := by
      let i0 : Fin d := ⟨0, hadm.one_le_dim⟩
      have hnorm1 : ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1 := by
        simp [PiLp.norm_single]
      refine ⟨(3 / 4 : ℝ) • EuclideanSpace.single i0 (1 : ℝ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, hnorm1, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num)]
        norm_num
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hnorm1, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num)]
        norm_num
    exact (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume hne
  have hae_swap : ∀ᵐ q ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
      (u q.2 - u (q.2 + q.1)) ^ 2 * stableLikeJumpKernel β α ψ κ q.2 (q.2 + q.1) = 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_shift
  have hae_h' : ∀ᵐ h : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        (u x - u (x + h)) ^ 2 * stableLikeJumpKernel β α ψ κ x (x + h) = 0 :=
    Measure.ae_ae_of_ae_prod hae_swap
  have hex_h : ∃ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        (u x - u (x + h)) ^ 2 * stableLikeJumpKernel β α ψ κ x (x + h) = 0 := by
    by_contra hnone
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆
        {h | ¬ (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
          (u x - u (x + h)) ^ 2 * stableLikeJumpKernel β α ψ κ x (x + h) = 0)} :=
      fun h hh hgood ↦ hnone ⟨h, hh, hgood⟩
    have h0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_h')
    exact hA_pos.ne' h0
  obtain ⟨h, ⟨hh_lt1, hh_gt⟩, hh_ae⟩ := hex_h
  rw [Metric.mem_ball, dist_zero_right] at hh_lt1
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hh_gt
  have hh_pos : 0 < ‖h‖ := by linarith
  have hstep : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, u x = u (x + h) := by
    filter_upwards [hh_ae] with x hx
    have hJ_pos : 0 < stableLikeJumpKernel β α ψ κ x (x + h) := by
      have hsub : ‖x - (x + h)‖ = ‖h‖ := by
        rw [show x - (x + h) = -h by abel, norm_neg]
      have hκ_pos := hκ.pos x (x + h)
      have hrad_pos : 0 < stableLikeRadialProfile β d α ψ ‖h‖ := by
        by_cases htop : β = ⊤
        · subst htop
          rw [stableLikeRadialProfile_top_of_mem_Ioc (d := d) (α := α) (ψ := ψ) ⟨hh_pos, hh_lt1.le⟩]
          exact Real.rpow_pos_of_pos hh_pos _
        · rw [stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hh_pos,
            hψ.eq_one_of_mem_Ioc ⟨hh_pos, hh_lt1.le⟩, inv_one, mul_one]
          exact Real.rpow_pos_of_pos hh_pos _
      rw [stableLikeJumpKernel_apply, hsub]
      exact mul_pos hκ_pos hrad_pos
    have hsq0 : (u x - u (x + h)) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_right hJ_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hiter : ∀ n : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, u x = u (x + (n : ℝ) • h) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hshift_n : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
          u (x + (n : ℝ) • h) = u (x + (n : ℝ) • h + h) :=
        (measurePreserving_add_right volume ((n : ℝ) • h)).quasiMeasurePreserving.ae hstep
      filter_upwards [ih, hshift_n] with x hx1 hx2
      rw [hx1, hx2, Nat.cast_succ, add_smul, one_smul, add_assoc]
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * R)
  have hshift_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      x + (N : ℝ) • h ∉ Metric.ball 0 R → u (x + (N : ℝ) • h) = 0 :=
    (measurePreserving_add_right volume ((N : ℝ) • h)).quasiMeasurePreserving.ae hu_zero
  filter_upwards [hu_zero, hiter N, hshift_zero] with x hx0 hxN hxN0
  by_cases hxB : x ∈ Metric.ball 0 R
  · rw [Metric.mem_ball, dist_zero_right] at hxB
    have hnot : x + (N : ℝ) • h ∉ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have htri := norm_sub_norm_le ((N : ℝ) • h) (-x)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg N)] at htri
      nlinarith
    rw [hxN, hxN0 hnot]; rfl
  · exact hx0 hxB

/-- **Elliptic Comparison Principle** on any bounded open set $W \subseteq \mathbb{R}^d$ with
`HasLocalInwardTranslation W`: if $u \in \mathcal{F}(\mathbb{R}^d)$ satisfies
$u^+ \in L^2(\mathbb{R}^d)$, $u \le 0$ a.e. outside $W$, and $\mathcal{E}_{\mathbb{R}^d}(u, \varphi)
\le 0$ for all nonnegative compactly supported Lipschitz functions $\varphi$ with
$\mathrm{tsupport}\, \varphi \subseteq W$, then $u \le 0$ a.e. on $\mathbb{R}^d$. -/
theorem elliptic_comparison_of_hasLocalInwardTranslation
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : HasLocalInwardTranslation W)
    (hW_bdd : Bornology.IsBounded W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hup_Lp : MemLp (fun x ↦ max (u x) 0) 2 volume)
    (hu_out : ∀ᵐ x ∂volume, x ∉ W → u x ≤ 0)
    (hsub : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u φ ≤ 0) :
    u ≤ᵐ[volume] 0 := by
  have hψ := hadm.hasTemperingProfile
  have hκ := hadm.hasEllipticHolderJumpCoeff
  let uPos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (u x) 0
  let uNeg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-u x) 0
  have hup_dom : uPos ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hψ hκ isNormalContraction_posPart hu
  have hun_dom : uNeg ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hψ hκ isNormalContraction_negPart hu
  have hup_zero : ∀ᵐ x ∂volume, x ∉ W → uPos x = 0 := by
    filter_upwards [hu_out] with x hx hnot
    exact max_eq_right (hx hnot)
  have hE_u_up_le : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u uPos ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set Eu := nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u
    have hEu_nn : 0 ≤ Eu := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ u
    set δ : ℝ := (ε / (Real.sqrt Eu + 1)) ^ 2
    have hδ : 0 < δ := by positivity
    obtain ⟨φ, K, hφ_supp, hφ_W, hφ_lip, hφ_nn, _, hφ_E⟩ :=
      exists_ccLip_approx_of_hasLocalInwardTranslation hadm hW hup_Lp hup_dom hup_zero hδ
    have hφ_pos : ∀ x, 0 ≤ φ x := hφ_nn (ae_of_all _ fun x ↦ le_max_right _ _)
    have hφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith
      hadm Set.univ hφ_supp hφ_lip
    have hdiff_dom := mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hup_dom hφ_dom
    have hdiff_symm : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x) =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ φ x - uPos x) (fun x ↦ φ x - uPos x) := by
      have h2 := mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hφ_dom hup_dom
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hdiff_dom,
        nonlocalEuclideanDirichletForm_self_eq_integral_prod h2]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
    have hsplit : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u uPos =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u φ +
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ u (fun x ↦ uPos x - φ x) := by
      have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hup_dom
      have h2 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hφ_dom
      have h3 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hdiff_dom
      have hi2 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hu hφ_dom
      have hi3 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hu hdiff_dom
      rw [h1, h2, h3, ← integral_add hi2 hi3]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
    have hcs : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u (fun x ↦ uPos x - φ x) ≤
        Real.sqrt Eu * Real.sqrt
          (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x)) := by
      have hcs2 : (nonlocalEuclideanDirichletForm β α ψ κ Set.univ u (fun x ↦ uPos x - φ x)) ^ 2 ≤
          Eu * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x) :=
        sq_nonlocalEuclideanDirichletForm_le hψ hκ hu hdiff_dom
      have hEd_nn := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ
        (fun x ↦ uPos x - φ x)
      have hsq_eq : (Real.sqrt Eu * Real.sqrt
          (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x))) ^ 2 =
          Eu * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x) := by
        rw [mul_pow, Real.sq_sqrt hEu_nn, Real.sq_sqrt hEd_nn]
      have hprod_nn : 0 ≤ Real.sqrt Eu * Real.sqrt
          (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [hcs2, hsq_eq, hprod_nn]
    have hsqrt_lt : Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x)) < ε / (Real.sqrt Eu + 1) := by
      rw [hdiff_symm]
      have h1 : Real.sqrt δ = ε / (Real.sqrt Eu + 1) := by
        dsimp only [δ]; exact Real.sqrt_sq (by positivity)
      rw [← h1]
      exact Real.sqrt_lt_sqrt (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ _) hφ_E
    have hterm_le : Real.sqrt Eu * Real.sqrt
        (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ uPos x - φ x) (fun x ↦ uPos x - φ x)) ≤ ε := by
      have h1 : Real.sqrt Eu * (ε / (Real.sqrt Eu + 1)) ≤ ε := by
        have hpos : 0 < Real.sqrt Eu + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith [Real.sqrt_nonneg Eu]
      exact (mul_le_mul_of_nonneg_left hsqrt_lt.le (Real.sqrt_nonneg Eu)).trans h1
    have hle_φ := hsub hφ_supp hφ_W hφ_lip hφ_pos
    linarith
  have hE_up_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u uPos =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ uPos uPos -
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ uPos uNeg := by
    have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hup_dom
    have h2 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hup_dom hup_dom
    have h3 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hup_dom hun_dom
    have hi2 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hup_dom hup_dom
    have hi3 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hup_dom hun_dom
    rw [h1, h2, h3, ← integral_sub hi2 hi3]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hu_split : ∀ r : ℝ, r = max r 0 - max (-r) 0 := fun r ↦ by
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]; ring
      · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]; ring
    have hq1 : u q.1 = uPos q.1 - uNeg q.1 := hu_split (u q.1)
    have hq2 : u q.2 = uPos q.2 - uNeg q.2 := hu_split (u q.2)
    have hdiff_u : u q.1 - u q.2 = (uPos q.1 - uPos q.2) - (uNeg q.1 - uNeg q.2) := by
      linarith [hq1, hq2]
    dsimp only; rw [hdiff_u]; ring
  have hE_pn : nonlocalEuclideanDirichletForm β α ψ κ Set.univ uPos uNeg ≤ 0 :=
    nonlocalEuclideanDirichletForm_posPart_negPart_nonpos hψ hκ hu
  have hE_up_nn : 0 ≤ nonlocalEuclideanDirichletForm β α ψ κ Set.univ uPos uPos :=
    nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ uPos
  have hE_up_zero : nonlocalEuclideanDirichletForm β α ψ κ Set.univ uPos uPos = 0 := by linarith
  obtain ⟨R₀, hR₀⟩ := hW_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have hup_zero_R : ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R₀ → uPos x = 0 := by
    filter_upwards [hup_zero] with x hx hnot
    exact hx fun hWmem ↦ hnot (hR₀ hWmem)
  have hup_ae0 : uPos =ᵐ[volume] 0 :=
    dirichletForm_eq_zero_imp_ae_zero hadm hup_dom hup_zero_R hE_up_zero
  filter_upwards [hup_ae0] with x hx
  have hmax0 : max (u x) 0 = 0 := hx
  exact max_eq_right_iff.mp hmax0

end EllipticComparison

/-! ### 2. Semigroup Time-Averages, Variational Identities, and Survival Semicontinuity -/

section SemigroupTimeAverage

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise time-integrated killed semigroup operator
$v(x) = \mathbf{1}_U(x) \int_a^b \int_U p_U(s, x, y)\, f(y)\, dy\, ds$. -/
noncomputable def timeAvgKilled
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (a b : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  U.indicator (fun z ↦ ∫ s in Ioc a b, ∫ y in U, pD U s z y * f y) x

lemma timeAvgKilled_def
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (a b : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeAvgKilled pD U a b f x =
      U.indicator (fun z ↦ ∫ s in Ioc a b, ∫ y in U, pD U s z y * f y) x := rfl

lemma timeAvgKilled_of_mem
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    timeAvgKilled pD U a b f x = ∫ s in Ioc a b, ∫ y in U, pD U s x y * f y := by
  rw [timeAvgKilled_def, Set.indicator_of_mem hx]

lemma timeAvgKilled_of_notMem
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ U) :
    timeAvgKilled pD U a b f x = 0 := by
  rw [timeAvgKilled_def, Set.indicator_of_notMem hx]

lemma timeAvgKilled_nonneg (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {a b : ℝ} (ha : 0 ≤ a)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y ∈ U, 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ timeAvgKilled pD U a b f x := by
  by_cases hx : x ∈ U
  · rw [timeAvgKilled_of_mem pD hx]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
    have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hU
    exact setIntegral_nonneg hU.measurableSet fun y hy ↦
      mul_nonneg (hp.nonneg hs_pos x y) (hf y hy)
  · rw [timeAvgKilled_of_notMem pD hx]

lemma timeAvgKilled_le_const (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y ∈ U, f y ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    timeAvgKilled pD U a b f x ≤ (b - a) * M := by
  by_cases hx : x ∈ U
  · rw [timeAvgKilled_of_mem pD hx]
    have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hU
    have hinner : ∀ s ∈ Ioc a b, ∫ y in U, pD U s x y * f y ≤ M := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
      have h1 : ∫ y in U, pD U s x y * f y ≤ ∫ y in U, pD U s x y * M := by
        by_cases hint : IntegrableOn (fun y ↦ pD U s x y * f y) U volume
        · exact setIntegral_mono_on hint ((hp.integrableOn hs_pos x).mul_const M)
            hU.measurableSet fun y hy ↦ mul_le_mul_of_nonneg_left (hf y hy) (hp.nonneg hs_pos x y)
        · rw [integral_undef hint]
          exact setIntegral_nonneg hU.measurableSet fun y _ ↦
            mul_nonneg (hp.nonneg hs_pos x y) hM
      have hsurv_le : ∫ y in U, pD U s x y ≤ 1 := by
        simpa [survivalProb_apply] using hp.survivalProb_le_one hs_pos x
      calc ∫ y in U, pD U s x y * f y
          ≤ ∫ y in U, pD U s x y * M := h1
        _ = (∫ y in U, pD U s x y) * M := integral_mul_const _ _
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right hsurv_le hM
        _ = M := one_mul M
    calc ∫ s in Ioc a b, ∫ y in U, pD U s x y * f y
        ≤ ∫ _s in Ioc a b, M := by
          by_cases hint : IntegrableOn (fun s ↦ ∫ y in U, pD U s x y * f y) (Ioc a b) volume
          · exact setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc hinner
          · rw [integral_undef hint]
            exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hM
      _ = (b - a) * M := by
          simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · rw [timeAvgKilled_of_notMem pD hx]
    exact mul_nonneg (sub_nonneg.mpr hab) hM

/-- Survival probability $s \mapsto P_s^D 1(x)$ is antitone on $(0, \infty)$ for every open
$D \subseteq \mathbb{R}^d$ and every $x \in \mathbb{R}^d$. -/
theorem survivalProb_antitoneOn (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d)) :
    AntitoneOn (fun s : ℝ ↦ survivalProb (pD D) D s x volume) (Ioi 0) :=
  fun _ hs _ _ hst ↦
    (hsys.killedFamily.isSymmetricSubMarkovDensity hD).survivalProb_antitone_time hs hst x

/-- Lower semicontinuity of $x \mapsto P_t^D 1(x)$ on any open set $D \subseteq \mathbb{R}^d$
for $t > 0$ (by Fatou's lemma and spatial continuity of $p_D(t, \cdot, y)$). -/
theorem lowerSemicontinuousOn_survivalProb (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) :
    LowerSemicontinuousOn (fun x ↦ survivalProb (pD D) D t x volume) D := by
  intro x hx c hc
  change c < survivalProb (pD D) D t x volume at hc
  rw [survivalProb_apply] at hc
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hcont := hsys.killedFamily.continuousOn_space hD ht
  -- Exhaust `D` from inside by open sets with compact closure in `D`.
  obtain ⟨K, hK_prop, hK_union⟩ := exists_compactClosure_exhaustion hD
  have hK_open : ∀ i, IsOpen (K i) := fun i ↦ (hK_prop i).1
  have hK_comp : ∀ i, IsCompact (closure (K i)) := fun i ↦ (hK_prop i).2.1.isCompact_closure
  have hK_sub : ∀ i, closure (K i) ⊆ D :=
    fun i ↦ (hK_prop i).2.2.1.trans (hK_prop (i + 1)).2.2.2
  have hK_mono : Monotone K :=
    monotone_nat_of_le_succ fun i ↦ subset_closure.trans (hK_prop i).2.2.1
  have hMCT_K : Tendsto (fun n : ℕ ↦ ∫ y in K n, pD D t x y) atTop
      (nhds (∫ y in D, pD D t x y)) := by
    have hcongr : ∀ n : ℕ, ∫ y in K n, pD D t x y =
        ∫ y in D, (K n).indicator (fun y ↦ pD D t x y) y := fun n ↦ by
      rw [setIntegral_indicator (hK_open n).measurableSet,
        inter_eq_right.mpr (subset_closure.trans (hK_sub n))]
    simp_rw [hcongr]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ pD D t x y)
      (fun n ↦ (hp.integrableOn ht x).1.indicator (hK_open n).measurableSet)
      (hp.integrableOn ht x) (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun z _ ↦ hp.nonneg ht x z) y)]
      exact Set.indicator_le_self' (fun z _ ↦ hp.nonneg ht x z) y
    · refine (ae_restrict_iff' hD.measurableSet).mpr (ae_of_all _ fun y hy ↦ ?_)
      rw [← hK_union, mem_iUnion] at hy
      obtain ⟨N, hN⟩ := hy
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      exact Set.indicator_of_mem (hK_mono hn hN) _
  obtain ⟨N, hN⟩ := (hMCT_K.eventually (lt_mem_nhds hc)).exists
  -- On a small closed ball `B̄(x, δ) ⊂ D`, `(z, y) ↦ pD D t z y` is continuous on the compact set
  -- `B̄(x, δ) × closure (K N)`, hence `z ↦ ∫ y in K N, pD D t z y` is continuous at `x`.
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hD x hx
  have hcb_sub : Metric.closedBall x (δ / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_ball
  have hcomp_prod : IsCompact (Metric.closedBall x (δ / 2) ×ˢ closure (K N)) :=
    (isCompact_closedBall x (δ / 2)).prod (hK_comp N)
  have hcont_prod : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t q.1 q.2) (Metric.closedBall x (δ / 2) ×ˢ closure (K N)) :=
    hcont.mono (Set.prod_mono hcb_sub (hK_sub N))
  obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn hcont_prod
  have hcont_int : ContinuousAt (fun z ↦ ∫ y in K N, pD D t z y) x := by
    refine continuousAt_of_dominated (bound := fun _ ↦ M)
      (eventually_of_mem (Metric.ball_mem_nhds x (half_pos hδ_pos)) fun z _ ↦
        (hp.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (eventually_of_mem (Metric.ball_mem_nhds x (half_pos hδ_pos)) fun z hz ↦
        (ae_restrict_iff' (hK_open N).measurableSet).mpr (ae_of_all _ fun y hy ↦
          hM (z, y) ⟨Metric.ball_subset_closedBall hz, subset_closure hy⟩))
      (integrableOn_const (by
        exact ((measure_mono subset_closure).trans_lt (hK_comp N).measure_lt_top).ne))
      ((ae_restrict_iff' (hK_open N).measurableSet).mpr (ae_of_all _ fun y hy ↦
        (hcont.continuousAt ((hD.prod hD).mem_nhds ⟨hx, hK_sub N (subset_closure hy)⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)))
  have hev : ∀ᶠ z in 𝓝 x, c < ∫ y in K N, pD D t z y :=
    hcont_int.eventually (lt_mem_nhds hN)
  refine (hev.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ ?_
  change c < survivalProb (pD D) D t z volume
  rw [survivalProb_apply]
  exact hz.trans_le (setIntegral_mono_set (hp.integrableOn ht z)
    (ae_of_all _ fun y ↦ hp.nonneg ht z y)
    (Eventually.of_forall (subset_closure.trans (hK_sub N))))

/-- Pointwise upgrade on an open set `W`: if `f` is lower semicontinuous on `W`, `g` is
continuous on `W`, and `f ≤ g` a.e. on `W`, then `f x ≤ g x` for every `x ∈ W`. -/
theorem ae_le_to_forall_of_lsc_continuous {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LowerSemicontinuousOn f W) (hg : ContinuousOn g W)
    (hle : ∀ᵐ x ∂volume.restrict W, f x ≤ g x) :
    ∀ x ∈ W, f x ≤ g x := by
  intro x hx
  by_contra hgt
  push Not at hgt
  let m : ℝ := (g x + f x) / 2
  have h1 : m < f x := by dsimp only [m]; linarith
  have h2 : g x < m := by dsimp only [m]; linarith
  have hU1 : ∀ᶠ z in 𝓝[W] x, m < f z := hf x hx m h1
  have hU2 : ∀ᶠ z in 𝓝[W] x, g z < m := (hg x hx).eventually (gt_mem_nhds h2)
  have hnhds : 𝓝[W] x = 𝓝 x := hW.nhdsWithin_eq hx
  rw [hnhds] at hU1 hU2
  have hW_ev : ∀ᶠ z in 𝓝 x, z ∈ W := hW.mem_nhds hx
  have hU : ∀ᶠ z in 𝓝 x, z ∈ W ∧ g z < f z :=
    (hW_ev.and (hU1.and hU2)).mono fun z ⟨hzW, hz1, hz2⟩ ↦ ⟨hzW, hz2.trans hz1⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hU
  have hball_pos : 0 < volume.restrict W (Metric.ball x r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr fun z hz ↦ (hr_sub (Metric.mem_ball.mp hz)).1]
    exact Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr_pos⟩
  have hball_zero : volume.restrict W (Metric.ball x r) = 0 :=
    measure_mono_null (fun z hz ↦ not_le.mpr (hr_sub (Metric.mem_ball.mp hz)).2) (ae_iff.mp hle)
  exact hball_pos.ne' hball_zero

/-- Pointwise continuity of $x \mapsto \int_U p_U(t, x, y)\, u(y)\, dy$ on an open set $U$
whenever $u$ is continuous with compact support contained in $U$. -/
theorem continuousOn_killed_integral_cc (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_U : tsupport u ⊆ U) :
    ContinuousOn (fun x ↦ ∫ y in U, pD U t x y * u y) U := by
  intro x hx
  have hcont := hsys.killedFamily.continuousOn_space hU ht
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hU
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU x hx
  have hcb_sub : Metric.closedBall x (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_ball
  have hK : IsCompact (tsupport u) := hu_supp.isCompact
  have hcomp_prod : IsCompact (Metric.closedBall x (δ / 2) ×ˢ tsupport u) :=
    (isCompact_closedBall x (δ / 2)).prod hK
  have hcont_prod : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD U t q.1 q.2 * u q.2) (Metric.closedBall x (δ / 2) ×ˢ tsupport u) :=
    (hcont.mono (Set.prod_mono hcb_sub hu_U)).mul (hu_cont.continuousOn.comp continuousOn_snd
      (fun _ _ ↦ mem_univ _))
  obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn hcont_prod
  have hcongr : ∀ z : EuclideanSpace ℝ (Fin d),
      (∫ y in U, pD U t z y * u y) = ∫ y in tsupport u, pD U t z y * u y := fun z ↦ by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hU.measurableSet.nullMeasurableSet hu_U
      (ae_of_all _ fun y hy ↦ ?_)
    rw [image_eq_zero_of_notMem_tsupport hy.2, mul_zero]
  have hcont_at : ContinuousAt (fun z ↦ ∫ y in tsupport u, pD U t z y * u y) x := by
    refine continuousAt_of_dominated (bound := fun _ ↦ M)
      (eventually_of_mem (Metric.ball_mem_nhds x (half_pos hδ_pos)) fun z _ ↦
        ((hp.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).mul hu_cont.measurable).aestronglyMeasurable)
      (eventually_of_mem (Metric.ball_mem_nhds x (half_pos hδ_pos)) fun z hz ↦
        (ae_restrict_iff' (isClosed_tsupport u).measurableSet).mpr (ae_of_all _ fun y hy ↦
          hM (z, y) ⟨Metric.ball_subset_closedBall hz, hy⟩))
      (integrableOn_const hK.measure_lt_top.ne)
      ((ae_restrict_iff' (isClosed_tsupport u).measurableSet).mpr (ae_of_all _ fun y hy ↦
        ((hcont.continuousAt ((hU.prod hU).mem_nhds ⟨hx, hu_U hy⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)).mul continuousAt_const))
  exact (hcont_at.congr (Eventually.of_forall fun z ↦ (hcongr z).symm)).continuousWithinAt

/-- Measurability, $L^2$-integrability, and Bochner-integral identification of `timeAvgKilled`:
for any open $U$, $0 \le a \le b$, and $f \in L^2(U)$ with measurable representative $f_0$,
`timeAvgKilled pD U a b f₀` is measurable, vanishes outside $U$, and agrees a.e. on $U$ with the
Bochner integral $\int_a^b S(s) f\, ds$ of `killedSemigroup hsys hU`. -/
theorem timeAvgKilled_ae_eq_bochner (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : Lp ℝ 2 (volume.restrict U)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_ae : f₀ =ᵐ[volume.restrict U] (f : EuclideanSpace ℝ (Fin d) → ℝ)) :
    Measurable (timeAvgKilled pD U a b f₀) ∧
      timeAvgKilled pD U a b f₀ =ᵐ[volume.restrict U]
        ((∫ s in Ioc a b, (killedSemigroup hsys hU).toStronglyContinuousSemigroup.realOperator s f :
          Lp ℝ 2 (volume.restrict U)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  let S := killedSemigroup hsys hU
  let S₀ := S.toStronglyContinuousSemigroup
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hU
  -- Measurability of `(s, x) ↦ ∫ y in U, pD U s x y * f₀ y`.
  have hmeas_sx : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ y in U, pD U q.1 q.2 y * f₀ y) := by
    have hjoint : Measurable (Function.uncurry
        (fun (q : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ↦
          pD U q.1 q.2 y * f₀ y)) :=
      (hp.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (hf₀_meas.comp measurable_snd)
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hmeas_v : Measurable (timeAvgKilled pD U a b f₀) := by
    have hmeas_int : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ s in Ioc a b, ∫ y in U, pD U s x y * f₀ y) :=
      hmeas_sx.stronglyMeasurable.integral_prod_left.measurable
    exact hmeas_int.indicator hU.measurableSet
  refine ⟨hmeas_v, ?_⟩
  -- Show `x ↦ ∫ s in Ioc a b, ∫ y in U, pD U s x y * f₀ y` lies in `L²(U)`.
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ ∫ y in U, pD U s x y * f₀ y
  have hF_sq : ∀ s ∈ Ioc a b, ∫ x in U, (F s x) ^ 2 ≤ ‖f‖ ^ 2 := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
    have hcoe : (fun x ↦ F s x) =ᵐ[volume.restrict U]
        ((S₀.realOperator s f : Lp ℝ 2 (volume.restrict U)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [killedSemigroup_realOperator]
      have hpos_nn : 0 < (s.toNNReal : ℝ) := by rwa [Real.coe_toNNReal s hs_pos.le]
      filter_upwards [coeFn_kernelCLM hp hpos_nn f] with x hx
      rw [hx, Real.coe_toNNReal s hs_pos.le]
      refine integral_congr_ae ?_
      filter_upwards [hf₀_ae] with y hy
      rw [hy]
    have hnorm : ∫ x in U, (F s x) ^ 2 = ‖S₀.realOperator s f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hcoe.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [hnorm]
    have hcon : ‖S₀.realOperator s f‖ ≤ ‖f‖ := by
      rw [killedSemigroup_realOperator]
      exact ((kernelCLM hp s.toNNReal).le_opNorm f).trans
        ((mul_le_mul_of_nonneg_right (norm_kernelCLM_le_one hp s.toNNReal)
          (norm_nonneg f)).trans_eq (one_mul _))
    nlinarith [norm_nonneg (S₀.realOperator s f), norm_nonneg f]
  have hF_prod_sq : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (F q.1 q.2) ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict U)) := by
    have hmeas_sq : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (F q.1 q.2) ^ 2)
        ((volume.restrict (Ioc a b)).prod (volume.restrict U)) :=
      (hmeas_sx.pow_const 2).aestronglyMeasurable
    refine (integrable_prod_iff hmeas_sq).mpr ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
      have hcoe : (fun x ↦ F s x) =ᵐ[volume.restrict U]
          ((S₀.realOperator s f : Lp ℝ 2 (volume.restrict U)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
        rw [killedSemigroup_realOperator]
        have hpos_nn : 0 < (s.toNNReal : ℝ) := by rwa [Real.coe_toNNReal s hs_pos.le]
        filter_upwards [coeFn_kernelCLM hp hpos_nn f] with x hx
        rw [hx, Real.coe_toNNReal s hs_pos.le]
        exact integral_congr_ae (hf₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      exact ((Lp.memLp (S₀.realOperator s f)).ae_eq hcoe.symm).integrable_sq
    · refine (integrableOn_const (C := ‖f‖ ^ 2) (by simp)).mono'
        (hmeas_sq.norm.integral_prod_right') ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      have hnn : 0 ≤ ∫ x in U, ‖F s x ^ 2‖ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hF_sq s hs
  have hv_Lp : MemLp (timeAvgKilled pD U a b f₀) 2 (volume.restrict U) := by
    rw [memLp_two_iff_integrable_sq hmeas_v.aestronglyMeasurable]
    have hJ : ∀ᵐ x ∂volume.restrict U,
        (timeAvgKilled pD U a b f₀ x) ^ 2 ≤ (b - a) * ∫ s in Ioc a b, (F s x) ^ 2 := by
      have hae_x : ∀ᵐ x ∂volume.restrict U, IntegrableOn (fun s ↦ (F s x) ^ 2) (Ioc a b) volume :=
        ((integrable_prod_iff' (hmeas_sx.pow_const 2).aestronglyMeasurable).mp hF_prod_sq).1
      filter_upwards [ae_restrict_mem hU.measurableSet, hae_x] with x hxU hx_int
      rw [timeAvgKilled_of_mem pD hxU]
      -- Cauchy-Schwarz on `Ioc a b`: `(∫_a^b F(s,x) ds)^2 ≤ (b - a) * ∫_a^b F(s,x)^2 ds`.
      have hF_int : IntegrableOn (fun s ↦ F s x) (Ioc a b) volume := by
        refine (hx_int.add (integrableOn_const (C := (1 : ℝ)) (by simp))).mono'
          ((hmeas_sx.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun s ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|F s x| - 1), sq_abs (F s x)]
      have hcs : (∫ s in Ioc a b, F s x) ^ 2 ≤ (b - a) * ∫ s in Ioc a b, (F s x) ^ 2 := by
        have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
        rcases eq_or_lt_of_le hlen with h0 | hpos
        · have hab_eq : a = b := by linarith
          subst hab_eq; simp
        · set avg : ℝ := (∫ s in Ioc a b, F s x) / (b - a)
          have hnn : 0 ≤ ∫ s in Ioc a b, (F s x - avg) ^ 2 :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
          have hexp : ∫ s in Ioc a b, (F s x - avg) ^ 2 =
              (∫ s in Ioc a b, (F s x) ^ 2) - 2 * avg * (∫ s in Ioc a b, F s x) +
                (b - a) * avg ^ 2 := by
            have h1 : IntegrableOn (fun s ↦ (F s x) ^ 2 - 2 * avg * F s x) (Ioc a b) volume :=
              hx_int.sub (hF_int.const_mul (2 * avg))
            have h2 := integrableOn_const (μ := volume) (s := Ioc a b) (C := avg ^ 2) (by simp)
            calc ∫ s in Ioc a b, (F s x - avg) ^ 2
                = ∫ s in Ioc a b, (((F s x) ^ 2 - 2 * avg * F s x) + avg ^ 2) :=
                  integral_congr_ae (ae_of_all _ fun s ↦ by ring)
              _ = (∫ s in Ioc a b, ((F s x) ^ 2 - 2 * avg * F s x)) + ∫ _s in Ioc a b, avg ^ 2 :=
                  integral_add h1 h2
              _ = (∫ s in Ioc a b, (F s x) ^ 2) - 2 * avg * (∫ s in Ioc a b, F s x) +
                    (b - a) * avg ^ 2 := by
                  rw [integral_sub hx_int (hF_int.const_mul (2 * avg)), integral_const_mul]
                  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hpos.le]
          rw [hexp] at hnn
          have hmul : (b - a) * avg = ∫ s in Ioc a b, F s x := mul_div_cancel₀ _ hpos.ne'
          nlinarith [sq_nonneg avg, hmul]
      exact hcs
    have hdom_int :
        Integrable (fun x ↦ (b - a) * ∫ s in Ioc a b, (F s x) ^ 2) (volume.restrict U) :=
      (hF_prod_sq.integral_prod_right.const_mul (b - a))
    refine hdom_int.mono' (hmeas_v.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hJ] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  -- Identify `hv_Lp.toLp _` with `∫ s in Ioc a b, S₀.realOperator s f` via inner products against
  -- every `g : Lp ℝ 2 (volume.restrict U)`.
  let vLp : Lp ℝ 2 (volume.restrict U) := hv_Lp.toLp (timeAvgKilled pD U a b f₀)
  let bLp : Lp ℝ 2 (volume.restrict U) := ∫ s in Ioc a b, S₀.realOperator s f
  have hboch_int : IntegrableOn (fun s ↦ S₀.realOperator s f) (Ioc a b) volume :=
    (S₀.continuous_realOperator_apply f).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv_eq_b : vLp = bLp := by
    refine ext_inner_right ℝ fun g ↦ ?_
    have hFg_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2 * g q.2)
        ((volume.restrict (Ioc a b)).prod (volume.restrict U)) := by
      have hg_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (g q.2) ^ 2)
          ((volume.restrict (Ioc a b)).prod (volume.restrict U)) := by
        have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc a b)) :=
          integrableOn_const (by simp)
        simpa using h1.mul_prod (Lp.memLp g).integrable_sq
      refine (hF_prod_sq.add hg_prod).mono'
        (hmeas_sx.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
        (ae_of_all _ fun q ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|F q.1 q.2| - |g q.2|), sq_abs (F q.1 q.2), sq_abs (g q.2)]
    have hLHS : ⟪vLp, g⟫_ℝ = ∫ s in Ioc a b, ∫ x in U, F s x * g x := by
      rw [L2.inner_def]
      have h1 : (∫ x in U, ⟪vLp x, g x⟫_ℝ) = ∫ x in U, (∫ s in Ioc a b, F s x) * g x := by
        refine integral_congr_ae ?_
        filter_upwards [hv_Lp.coeFn_toLp, ae_restrict_mem hU.measurableSet] with x hx hxU
        rw [hx, timeAvgKilled_of_mem pD hxU, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [h1]
      calc ∫ x in U, (∫ s in Ioc a b, F s x) * g x
          = ∫ x in U, ∫ s in Ioc a b, F s x * g x :=
            integral_congr_ae (ae_of_all _ fun x ↦ (integral_mul_const _ _).symm)
        _ = ∫ s in Ioc a b, ∫ x in U, F s x * g x :=
            (integral_integral_swap hFg_prod).symm
    have hRHS : ⟪bLp, g⟫_ℝ = ∫ s in Ioc a b, ∫ x in U, F s x * g x := by
      have hcomm := (innerSL ℝ g).integral_comp_comm hboch_int
      have h1 : ⟪bLp, g⟫_ℝ = ∫ s in Ioc a b, ⟪S₀.realOperator s f, g⟫_ℝ := by
        rw [real_inner_comm, ← innerSL_apply_apply ℝ g bLp, ← hcomm]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only; rw [innerSL_apply_apply, real_inner_comm])
      rw [h1]
      refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs ↦ ?_)
      have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
      rw [killedSemigroup_realOperator, inner_kernelCLM_eq_integral hp
        (by rwa [Real.coe_toNNReal s hs_pos.le]) f g, Real.coe_toNNReal s hs_pos.le]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      congr 1
      exact integral_congr_ae (hf₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hLHS, hRHS]
  change timeAvgKilled pD U a b f₀ =ᵐ[volume.restrict U] (bLp : EuclideanSpace ℝ (Fin d) → ℝ)
  rw [← hv_eq_b]
  exact hv_Lp.coeFn_toLp.symm

/-- **Variational identity for semigroup time-averages** on any open set $U$ with
`HasLocalInwardTranslation U`: for $0 \le a \le b$ and $f \in L^2(U)$ with measurable
representative $f_0$, $v := \mathrm{timeAvgKilled}\, p_D\, U\, a\, b\, f_0 \in
\mathcal{F}(\mathbb{R}^d)$ and for every compactly supported Lipschitz $\varphi$ with
$\mathrm{tsupport}\, \varphi \subseteq U$,
$$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(v, \varphi) =
  \langle S(a) f - S(b) f, \varphi \rangle_{L^2(U)}.$$ -/
theorem timeAvgKilled_variational_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : HasLocalInwardTranslation U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : Lp ℝ 2 (volume.restrict U)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_ae : f₀ =ᵐ[volume.restrict U] (f : EuclideanSpace ℝ (Fin d) → ℝ)) :
    timeAvgKilled pD U a b f₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
        (hφ_supp : HasCompactSupport φ) (_hφ_U : tsupport φ ⊆ U) (hφ_lip : LipschitzWith K φ),
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (timeAvgKilled pD U a b f₀) φ =
          ⟪(killedSemigroup hsys hU.isOpen).toStronglyContinuousSemigroup.realOperator a f -
            (killedSemigroup hsys hU.isOpen).toStronglyContinuousSemigroup.realOperator b f,
            (memLp_two_of_continuous_hasCompactSupport (D := U)
              hφ_lip.continuous hφ_supp).toLp φ⟫_ℝ := by
  let S := killedSemigroup hsys hU.isOpen
  let S₀ := S.toStronglyContinuousSemigroup
  have hmild := S₀.isMildSolution_realOperator f
  have hint_a : (∫ s in Ioc 0 a, S₀.realOperator s f) ∈ S₀.generator.domain :=
    hmild.integral_mem_domain ha
  have hint_b : (∫ s in Ioc 0 b, S₀.realOperator s f) ∈ S₀.generator.domain :=
    hmild.integral_mem_domain (ha.trans hab)
  have hsplit : (∫ s in Ioc a b, S₀.realOperator s f) =
      (∫ s in Ioc 0 b, S₀.realOperator s f) - ∫ s in Ioc 0 a, S₀.realOperator s f := by
    have hcont : Continuous (fun s ↦ S₀.realOperator s f) := S₀.continuous_realOperator_apply f
    have hi1 : IntegrableOn (fun s ↦ S₀.realOperator s f) (Ioc 0 a) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s ↦ S₀.realOperator s f) (Ioc a b) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hunion := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2
    rw [Ioc_union_Ioc_eq_Ioc ha hab] at hunion
    exact eq_sub_of_add_eq' hunion.symm
  have hbLp_dom : (∫ s in Ioc a b, S₀.realOperator s f) ∈ S₀.generator.domain := by
    rw [hsplit]; exact S₀.generator.domain.sub_mem hint_b hint_a
  have hgen_eq : S₀.generator ⟨∫ s in Ioc a b, S₀.realOperator s f, hbLp_dom⟩ =
      S₀.realOperator b f - S₀.realOperator a f := by
    have hmk : (⟨∫ s in Ioc a b, S₀.realOperator s f, hbLp_dom⟩ : S₀.generator.domain) =
        ⟨∫ s in Ioc 0 b, S₀.realOperator s f, hint_b⟩ -
          ⟨∫ s in Ioc 0 a, S₀.realOperator s f, hint_a⟩ := Subtype.ext hsplit
    rw [hmk, S₀.generator.map_sub, hmild.map_integral_eq_sub (ha.trans hab),
      hmild.map_integral_eq_sub ha]
    abel
  obtain ⟨hv_meas, hv_ae_U⟩ := timeAvgKilled_ae_eq_bochner hsys hU.isOpen ha hab f hf₀_meas hf₀_ae
  have hv_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ U → timeAvgKilled pD U a b f₀ x = 0 :=
    ae_of_all _ fun x hx ↦ timeAvgKilled_of_notMem pD hx
  have hform_dom : (∫ s in Ioc a b, S₀.realOperator s f) ∈ semigroupFormDom S :=
    (mem_semigroupFormDom_of_mem_generator (killedSemigroup_inner_comm hsys hU.isOpen)
      ⟨∫ s in Ioc a b, S₀.realOperator s f, hbLp_dom⟩).1
  refine ⟨(semigroupFormDom_killed_iff hsys hU hv_meas hv_ae_U hv_zero).mp hform_dom, ?_⟩
  intro K φ hφ_supp hφ_U hφ_lip
  let φLp := (memLp_two_of_continuous_hasCompactSupport (D := U) hφ_lip.continuous hφ_supp).toLp φ
  have hφ_form := (semigroupForm_killed_ccLip hsys hU.isOpen hφ_supp hφ_lip hφ_U).1
  have hφ_ae_U : φ =ᵐ[volume.restrict U] (φLp : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (memLp_two_of_continuous_hasCompactSupport (D := U) hφ_lip.continuous hφ_supp).coeFn_toLp.symm
  have hφ_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ U → φ x = 0 :=
    ae_of_all _ fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_U hm)
  have hbi := semigroupFormBilin_killed_eq hsys hU hform_dom hφ_form hv_meas
    hφ_lip.continuous.measurable hv_ae_U hφ_ae_U hv_zero hφ_zero
  rw [← hbi, semigroupFormBilin_eq_neg_inner_generator (killedSemigroup_inner_comm hsys hU.isOpen)
    ⟨∫ s in Ioc a b, S₀.realOperator s f, hbLp_dom⟩ hφ_form, hgen_eq, ← inner_neg_left, neg_sub]

/-- **Upper survival variational inequality** for cutoff initial data $f_R = \mathbf{1}_{D \cap
B(0, R)}$: the scaled time-average $v_R = t^{-1}\mathrm{timeAvgKilled}\,p_D\,D\,0\,t\,f_R$ lies in
$\mathcal{F}(\mathbb{R}^d)$, satisfies $0 \le v_R \le 1$, vanishes outside $D$, and obeys
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(v_R, \varphi) \le t^{-1}\int_D \varphi$ for every
nonnegative $\varphi \in C_c^{\mathrm{Lip}}(D)$. -/
theorem timeAvgKilled_upper_variational_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D)
    {t : ℝ} (ht : 0 < t) (R : ℝ) :
    let fR : EuclideanSpace ℝ (Fin d) → ℝ := (D ∩ Metric.ball 0 R).indicator 1
    let vR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ t⁻¹ * timeAvgKilled pD D 0 t fR x
    vR ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∀ x, 0 ≤ vR x) ∧ (∀ x, vR x ≤ 1) ∧ (∀ x, x ∉ D → vR x = 0) ∧
      (∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCompactSupport φ → tsupport φ ⊆ D → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ vR φ ≤
          t⁻¹ * ∫ x in D, φ x) := by
  intro fR vR
  have hmeas_set : MeasurableSet (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    hD.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hfR_meas : Measurable fR := measurable_const.indicator hmeas_set
  have hfR_nn : ∀ y, 0 ≤ fR y := fun y ↦ by
    dsimp only [fR]; by_cases h : y ∈ D ∩ Metric.ball 0 R <;> simp [h]
  have hfR_le1 : ∀ y, fR y ≤ 1 := fun y ↦ by
    dsimp only [fR]; by_cases h : y ∈ D ∩ Metric.ball 0 R <;> simp [h]
  have hfR_Lp : MemLp fR 2 (volume.restrict D) := by
    rw [memLp_two_iff_integrable_sq hfR_meas.aestronglyMeasurable]
    have hfin : volume.restrict D (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hdom : Integrable
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℝ)))
        (volume.restrict D) :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const (C := (1 : ℝ)) hfin)
    refine hdom.mono' (hfR_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [fR]
    by_cases h : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · by_cases hDmem : x ∈ D <;> simp [h, hDmem]
    · simp [h]
  let fRLp : Lp ℝ 2 (volume.restrict D) := hfR_Lp.toLp fR
  have hfR_ae : fR =ᵐ[volume.restrict D] (fRLp : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hfR_Lp.coeFn_toLp.symm
  obtain ⟨hw_dom, hw_var⟩ := timeAvgKilled_variational_eq hsys hD le_rfl ht.le fRLp hfR_meas hfR_ae
  refine ⟨mem_nonlocalEuclideanDirichletDomain_const_mul hw_dom t⁻¹, ?_, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (inv_nonneg.mpr ht.le)
      (timeAvgKilled_nonneg hsys hD.isOpen le_rfl (fun y _ ↦ hfR_nn y) x)
  · intro x
    have hle := timeAvgKilled_le_const hsys hD.isOpen le_rfl ht.le zero_le_one
      (fun y _ ↦ hfR_le1 y) x
    rw [sub_zero, mul_one] at hle
    calc t⁻¹ * timeAvgKilled pD D 0 t fR x ≤ t⁻¹ * t :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  · intro x hx
    rw [show vR x = t⁻¹ * timeAvgKilled pD D 0 t fR x from rfl,
      timeAvgKilled_of_notMem pD hx, mul_zero]
  · intro K φ hφ_supp hφ_D hφ_lip hφ_nn
    have hS0 : (killedSemigroup hsys hD.isOpen).toStronglyContinuousSemigroup.realOperator 0 fRLp =
        fRLp :=
      (killedSemigroup hsys hD.isOpen).toStronglyContinuousSemigroup.realOperator_zero_apply fRLp
    let φLp := (memLp_two_of_continuous_hasCompactSupport (D := D) hφ_lip.continuous hφ_supp).toLp φ
    have hφ_ae : (φLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] φ :=
      (memLp_two_of_continuous_hasCompactSupport (D := D) hφ_lip.continuous hφ_supp).coeFn_toLp
    have hφ_int : IntegrableOn φ D volume :=
      (hφ_lip.continuous.integrable_of_hasCompactSupport hφ_supp).integrableOn
    have hSt_nn : 0 ≤ ⟪(killedSemigroup hsys hD.isOpen).toStronglyContinuousSemigroup.realOperator
        t fRLp, φLp⟫_ℝ := by
      have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
      rw [killedSemigroup_realOperator,
        inner_kernelCLM_eq_integral hp (by rwa [Real.coe_toNNReal t ht.le]) fRLp φLp,
        Real.coe_toNNReal t ht.le]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hφ_ae] with x hx
      refine mul_nonneg ?_ (hx ▸ hφ_nn x)
      refine integral_nonneg_of_ae ?_
      filter_upwards [hfR_ae] with y hy
      exact mul_nonneg (hp.nonneg ht x y) (hy ▸ hfR_nn y)
    have hfR_inner : ⟪fRLp, φLp⟫_ℝ ≤ ∫ x in D, φ x := by
      rw [L2.inner_def]
      have hcongr : (∫ x in D, ⟪(fRLp : EuclideanSpace ℝ (Fin d) → ℝ) x,
          (φLp : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) = ∫ x in D, fR x * φ x := by
        refine integral_congr_ae ?_
        filter_upwards [hfR_ae, hφ_ae] with x hx1 hx2
        rw [← hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hcongr]
      have hfRφ_int : IntegrableOn (fun x ↦ fR x * φ x) D volume :=
        hφ_int.mono' (hfR_meas.mul hφ_lip.continuous.measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hfR_nn x) (hφ_nn x))]
            exact (mul_le_mul_of_nonneg_right (hfR_le1 x) (hφ_nn x)).trans_eq (one_mul _))
      exact setIntegral_mono_on hfRφ_int hφ_int hD.isOpen.measurableSet fun x _ ↦
        (mul_le_mul_of_nonneg_right (hfR_le1 x) (hφ_nn x)).trans_eq (one_mul _)
    have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ vR φ =
        t⁻¹ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (timeAvgKilled pD D 0 t fR) φ :=
      nonlocalEuclideanDirichletForm_const_mul_left β α ψ κ Set.univ t⁻¹ _ _
    rw [hE_eq, show (1 / 2 : ℝ) * (t⁻¹ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (timeAvgKilled pD D 0 t fR) φ) =
      t⁻¹ * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (timeAvgKilled pD D 0 t fR) φ) by ring,
      hw_var hφ_supp hφ_D hφ_lip, hS0, inner_sub_left]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)

/-- **Lower survival variational inequality** on a bounded open set $U$ with
`HasLocalInwardTranslation U`: the scaled time-average
$v(x) = t^{-1}\mathrm{timeAvgKilled}\,p_D\,U\,t\,(2t)\,\mathbf{1}_U(x)$ lies in
$\mathcal{F}(\mathbb{R}^d)$, satisfies $P_{2t}^U 1(x) \le v(x) \le P_t^U 1(x)$ on $U$, vanishes
outside $U$, and is superharmonic in the weak sense
$0 \le \frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(v, \varphi)$ for all nonnegative
$\varphi \in C_c^{\mathrm{Lip}}(U)$. -/
theorem timeAvgKilled_lower_variational_ge (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : HasLocalInwardTranslation U)
    (hU_bdd : Bornology.IsBounded U) {t : ℝ} (ht : 0 < t) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := U.indicator 1
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ t⁻¹ * timeAvgKilled pD U t (2 * t) f x
    v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x, x ∉ U → v x = 0) ∧
      (∀ x ∈ U, survivalProb (pD U) U (2 * t) x volume ≤ v x) ∧
      (∀ x ∈ U, v x ≤ survivalProb (pD U) U t x volume) ∧
      (∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCompactSupport φ → tsupport φ ⊆ U → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
        0 ≤ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v φ) := by
  intro f v
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hU.isOpen
  have hf_meas : Measurable f := measurable_const.indicator hU.isOpen.measurableSet
  have hU_fin : volume U ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hU_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    exact ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  have hf_Lp : MemLp f 2 (volume.restrict U) := by
    rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
    have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (volume.restrict U) :=
      integrableOn_const hU_fin
    refine hconst.mono' (hf_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [f]; by_cases hx : x ∈ U <;> simp [hx]
  let fLp : Lp ℝ 2 (volume.restrict U) := hf_Lp.toLp f
  have hf_ae : f =ᵐ[volume.restrict U] (fLp : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hf_Lp.coeFn_toLp.symm
  have hle2 : t ≤ 2 * t := by linarith
  obtain ⟨hw_dom, hw_var⟩ := timeAvgKilled_variational_eq hsys hU ht.le hle2 fLp hf_meas hf_ae
  have hsurv_eq : ∀ x ∈ U,
      timeAvgKilled pD U t (2 * t) f x =
        ∫ s in Ioc t (2 * t), survivalProb (pD U) U s x volume := fun x hx ↦ by
    rw [timeAvgKilled_of_mem pD hx]
    refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s _ ↦ ?_)
    rw [survivalProb_apply]
    refine setIntegral_congr_ae hU.isOpen.measurableSet (ae_of_all _ fun y hy ↦ ?_)
    dsimp only [f]; rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
  have hsurv_int : ∀ x ∈ U,
      IntegrableOn (fun s ↦ survivalProb (pD U) U s x volume) (Ioc t (2 * t)) volume :=
    fun x _ ↦ by
    have hmeas_s : Measurable (fun s ↦ survivalProb (pD U) U s x volume) := by
      have heq : (fun s ↦ survivalProb (pD U) U s x volume) =
          fun s ↦ ∫ y in U, pD U s x y := funext fun s ↦ survivalProb_apply _ _ _ _ _
      rw [heq]
      have hj : Measurable (Function.uncurry (fun s y ↦ pD U s x y)) :=
        hp.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hmeas_s.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hs_pos : 0 < s := lt_trans ht hs.1
    rw [survivalProb_apply, Real.norm_of_nonneg
      (setIntegral_nonneg hU.isOpen.measurableSet fun y _ ↦ hp.nonneg hs_pos x y)]
    simpa [survivalProb_apply] using hp.survivalProb_le_one hs_pos x
  have hvol_Ioc : (volume : Measure ℝ).real (Ioc t (2 * t)) = t := by
    simp [Measure.real, Real.volume_Ioc, show 2 * t - t = t by ring, ENNReal.toReal_ofReal ht.le]
  refine ⟨mem_nonlocalEuclideanDirichletDomain_const_mul hw_dom t⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine mul_nonneg (inv_nonneg.mpr ht.le)
      (timeAvgKilled_nonneg hsys hU.isOpen ht.le (fun y hy ↦ ?_) x)
    dsimp only [f]; rw [Set.indicator_of_mem hy, Pi.one_apply]; exact zero_le_one
  · intro x hx
    rw [show v x = t⁻¹ * timeAvgKilled pD U t (2 * t) f x from rfl,
      timeAvgKilled_of_notMem pD hx, mul_zero]
  · intro x hx
    dsimp only [v]
    rw [hsurv_eq x hx]
    have hanti := survivalProb_antitoneOn hsys hU.isOpen x
    have h2t : (0 : ℝ) < 2 * t := by linarith
    have hle : ∫ _s in Ioc t (2 * t), survivalProb (pD U) U (2 * t) x volume ≤
        ∫ s in Ioc t (2 * t), survivalProb (pD U) U s x volume :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hsurv_int x hx) measurableSet_Ioc
        fun s hs ↦ hanti (lt_trans ht hs.1) h2t hs.2
    rw [setIntegral_const, smul_eq_mul, hvol_Ioc] at hle
    calc survivalProb (pD U) U (2 * t) x volume
        = t⁻¹ * (t * survivalProb (pD U) U (2 * t) x volume) := by
          rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      _ ≤ t⁻¹ * ∫ s in Ioc t (2 * t), survivalProb (pD U) U s x volume :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
  · intro x hx
    dsimp only [v]
    rw [hsurv_eq x hx]
    have hanti := survivalProb_antitoneOn hsys hU.isOpen x
    have hle : ∫ s in Ioc t (2 * t), survivalProb (pD U) U s x volume ≤
        ∫ _s in Ioc t (2 * t), survivalProb (pD U) U t x volume :=
      setIntegral_mono_on (hsurv_int x hx) (integrableOn_const (by simp)) measurableSet_Ioc
        fun s hs ↦ hanti ht (lt_trans ht hs.1) hs.1.le
    rw [setIntegral_const, smul_eq_mul, hvol_Ioc] at hle
    calc t⁻¹ * ∫ s in Ioc t (2 * t), survivalProb (pD U) U s x volume
        ≤ t⁻¹ * (t * survivalProb (pD U) U t x volume) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
      _ = survivalProb (pD U) U t x volume := by
          rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · intro K φ hφ_supp hφ_U hφ_lip hφ_nn
    let φLp := (memLp_two_of_continuous_hasCompactSupport (D := U) hφ_lip.continuous hφ_supp).toLp φ
    have hφ_ae : (φLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U] φ :=
      (memLp_two_of_continuous_hasCompactSupport (D := U) hφ_lip.continuous hφ_supp).coeFn_toLp
    have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v φ =
        t⁻¹ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (timeAvgKilled pD U t (2 * t) f) φ :=
      nonlocalEuclideanDirichletForm_const_mul_left β α ψ κ Set.univ t⁻¹ _ _
    rw [hE_eq, show (1 / 2 : ℝ) * (t⁻¹ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (timeAvgKilled pD U t (2 * t) f) φ) =
      t⁻¹ * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (timeAvgKilled pD U t (2 * t) f) φ) by ring,
      hw_var hφ_supp hφ_U hφ_lip]
    refine mul_nonneg (inv_nonneg.mpr ht.le) ?_
    rw [inner_sub_left, sub_nonneg]
    have h2t : 0 < 2 * t := by linarith
    rw [killedSemigroup_realOperator, killedSemigroup_realOperator,
      inner_kernelCLM_eq_integral hp (by rwa [Real.coe_toNNReal (2 * t) h2t.le]) fLp φLp,
      inner_kernelCLM_eq_integral hp (by rwa [Real.coe_toNNReal t ht.le]) fLp φLp,
      Real.coe_toNNReal (2 * t) h2t.le, Real.coe_toNNReal t ht.le]
    have hinner_eq : ∀ s : ℝ, 0 < s →
        (∫ x in U, (∫ y in U, pD U s x y * (fLp : EuclideanSpace ℝ (Fin d) → ℝ) y) *
          (φLp : EuclideanSpace ℝ (Fin d) → ℝ) x) =
          ∫ x in U, survivalProb (pD U) U s x volume * φ x := fun s _ ↦ by
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae] with x hx
      rw [hx, survivalProb_apply]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hf_ae, ae_restrict_mem hU.isOpen.measurableSet] with y hy hyU
      rw [← hy]; dsimp only [f]; rw [Set.indicator_of_mem hyU, Pi.one_apply, mul_one]
    rw [hinner_eq t ht, hinner_eq (2 * t) h2t]
    have hφ_int : IntegrableOn φ U volume :=
      (hφ_lip.continuous.integrable_of_hasCompactSupport hφ_supp).integrableOn
    have hint_s : ∀ s : ℝ, 0 < s →
        IntegrableOn (fun x ↦ survivalProb (pD U) U s x volume * φ x) U volume := fun s hs ↦ by
      have hmeas_x : Measurable (fun x ↦ survivalProb (pD U) U s x volume) := by
        have heq : (fun x ↦ survivalProb (pD U) U s x volume) =
            fun x ↦ ∫ y in U, pD U s x y := funext fun x ↦ survivalProb_apply _ _ _ _ _
        rw [heq]
        have hj : Measurable (Function.uncurry (fun x y ↦ pD U s x y)) :=
          hp.measurable.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      exact hφ_int.mono' (hmeas_x.mul hφ_lip.continuous.measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          have hnn : 0 ≤ ∫ y in U, pD U s x y :=
            setIntegral_nonneg hU.isOpen.measurableSet fun y _ ↦ hp.nonneg hs x y
          rw [survivalProb_apply, Real.norm_of_nonneg (mul_nonneg hnn (hφ_nn x))]
          have hle1 : ∫ y in U, pD U s x y ≤ 1 := by
            simpa [survivalProb_apply] using hp.survivalProb_le_one hs x
          exact (mul_le_mul_of_nonneg_right hle1 (hφ_nn x)).trans_eq (one_mul _))
    exact setIntegral_mono_on (hint_s (2 * t) h2t) (hint_s t ht) hU.isOpen.measurableSet fun x _ ↦
      mul_le_mul_of_nonneg_right (survivalProb_antitoneOn hsys hU.isOpen x ht h2t hle2) (hφ_nn x)

/-- Continuity of $x \mapsto P_t^U 1(x)$ on a bounded open set $U$ when $p_U(t, \cdot, \cdot)$ is
uniformly bounded on $U \times U$. -/
theorem continuousOn_survivalProb_of_bounded (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {t M : ℝ} (ht : 0 < t) (hM : ∀ x ∈ U, ∀ y ∈ U, pD U t x y ≤ M) :
    ContinuousOn (fun x ↦ survivalProb (pD U) U t x volume) U := by
  intro x hx
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hU
  have hcont := hsys.killedFamily.continuousOn_space hU ht
  have hU_fin : volume U ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hU_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    exact ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  have heq : (fun z ↦ survivalProb (pD U) U t z volume) = fun z ↦ ∫ y in U, pD U t z y :=
    funext fun z ↦ survivalProb_apply _ _ _ _ _
  rw [heq]
  have hca : ContinuousAt (fun z ↦ ∫ y in U, pD U t z y) x := by
    refine continuousAt_of_dominated (bound := fun _ ↦ M)
      (eventually_of_mem (hU.mem_nhds hx) fun z _ ↦
        (hp.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
        (ae_restrict_iff' hU.measurableSet).mpr (ae_of_all _ fun y hy ↦ by
          rw [Real.norm_of_nonneg (hp.nonneg ht z y)]
          exact hM z hz y hy))
      (integrableOn_const hU_fin)
      ((ae_restrict_iff' hU.measurableSet).mpr (ae_of_all _ fun y hy ↦
        (hcont.continuousAt ((hU.prod hU).mem_nhds ⟨hx, hy⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)))
  exact hca.continuousWithinAt

/-- **Pointwise upper survival comparison via a barrier**: on any bounded open $W \subseteq D$
(both satisfying `HasLocalInwardTranslation`), if $w \in \mathcal{F}(\mathbb{R}^d)$ is continuous
on $W$, nonnegative a.e. on $\mathbb{R}^d$, $\ge 1$ a.e. on $D \setminus W$, and satisfies
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, \varphi) \ge t^{-1}\int_W \varphi$ for all nonnegative
$\varphi \in C_c^{\mathrm{Lip}}(W)$, then $P_t^D 1(x) \le w(x)$ for every $x \in W$. -/
theorem survivalProb_le_of_barrier (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasLocalInwardTranslation D) (hW : HasLocalInwardTranslation W)
    (hW_sub : W ⊆ D) (hW_bdd : Bornology.IsBounded W) {t : ℝ} (ht : 0 < t)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_cont : ContinuousOn w W)
    (hw_nonneg : ∀ᵐ x ∂volume, 0 ≤ w x)
    (hw_D_diff_W : ∀ᵐ x ∂volume, x ∈ D \ W → 1 ≤ w x)
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
      t⁻¹ * ∫ x in W, φ x ≤ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ) :
    ∀ x ∈ W, survivalProb (pD D) D t x volume ≤ w x := by
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  have hW_fin : volume W ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hW_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    exact ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  -- Compare each cutoff time-average `v_n ≤ w` a.e. by elliptic comparison.
  let fN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (D ∩ Metric.ball 0 (n : ℝ)).indicator 1
  let vN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ t⁻¹ * timeAvgKilled pD D 0 t (fN n) x
  have hvN_le : ∀ n : ℕ, vN n ≤ᵐ[volume] w := fun n ↦ by
    obtain ⟨hv_dom, hv_nn, hv_le1, hv_zero, hv_var⟩ :=
      timeAvgKilled_upper_variational_le hsys hD ht (n : ℝ)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ vN n x - w x
    have hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hv_dom hw_dom
    have hu_out : ∀ᵐ x ∂volume, x ∉ W → u x ≤ 0 := by
      filter_upwards [hw_nonneg, hw_D_diff_W] with x hxnn hxDW hxnotW
      dsimp only [u]
      by_cases hxDmem : x ∈ D
      · linarith [hv_le1 x, hxDW ⟨hxDmem, hxnotW⟩]
      · linarith [hv_zero x hxDmem, hxnn]
    have hup_Lp : MemLp (fun x ↦ max (u x) 0) 2 volume := by
      have hmeas : Measurable (fun x ↦ max (u x) 0) := hu_dom.1.max measurable_const
      rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
      have hdom : Integrable (W.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) volume :=
        (integrable_indicator_iff hW.isOpen.measurableSet).mpr (integrableOn_const hW_fin)
      refine hdom.mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hu_out, hw_nonneg] with x hxout hxnn
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hxW : x ∈ W
      · rw [Set.indicator_of_mem hxW]
        have h1 : 0 ≤ max (u x) 0 := le_max_right _ _
        have h2 : max (u x) 0 ≤ 1 := max_le (by dsimp only [u]; linarith [hv_le1 x]) zero_le_one
        nlinarith
      · rw [Set.indicator_of_notMem hxW, max_eq_right (hxout hxW), sq, zero_mul]
    have hu_sub : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u φ ≤ 0 := by
      intro K φ hφ_supp hφ_W hφ_lip hφ_nn
      have hφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith
        hsys.admissible Set.univ hφ_supp hφ_lip
      have hsplit : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u φ =
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ (vN n) φ -
            nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ := by
        have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu_dom hφ_dom
        have h2 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hv_dom hφ_dom
        have h3 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hw_dom hφ_dom
        have hi2 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hv_dom hφ_dom
        have hi3 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hw_dom hφ_dom
        rw [h1, h2, h3, ← integral_sub hi2 hi3]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only [u]; ring
      have hint_eq : ∫ x in D, φ x = ∫ x in W, φ x :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          hD.isOpen.measurableSet.nullMeasurableSet hW_sub
          (ae_of_all _ fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hφ_W h))
      have h1 := hv_var hφ_supp (hφ_W.trans hW_sub) hφ_lip hφ_nn
      have h2 := hw_super hφ_supp hφ_W hφ_lip hφ_nn
      rw [hint_eq] at h1
      linarith
    have hu_le0 := elliptic_comparison_of_hasLocalInwardTranslation hsys.admissible hW hW_bdd
      hu_dom hup_Lp hu_out hu_sub
    filter_upwards [hu_le0] with x hx
    exact sub_nonpos.mp hx
  -- Let `n → ∞` and upgrade to pointwise on `W` via monotonicity + lower semicontinuity.
  have hae_all : ∀ᵐ x ∂volume, ∀ n : ℕ, vN n x ≤ w x := ae_all_iff.mpr hvN_le
  have hsurv_ae : ∀ᵐ x ∂volume.restrict W, survivalProb (pD D) D t x volume ≤ w x := by
    refine (ae_restrict_iff' hW.isOpen.measurableSet).mpr ?_
    filter_upwards [hae_all] with x hxn hxW
    have hxD : x ∈ D := hW_sub hxW
    -- Show `vN n x → t⁻¹ * ∫ s in Ioc 0 t, survivalProb (pD D) D s x volume` by DCT.
    have hinner_lim : ∀ s ∈ Ioc (0 : ℝ) t,
        Tendsto (fun n : ℕ ↦ ∫ y in D, pD D s x y * fN n y) atTop
          (nhds (survivalProb (pD D) D s x volume)) := fun s hs ↦ by
      rw [survivalProb_apply]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ pD D s x y)
        (fun n ↦ ((hp.integrableOn hs.1 x).1.mul
          (measurable_const.indicator
            (hD.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet)).aestronglyMeasurable))
        (hp.integrableOn hs.1 x) (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
      · dsimp only [fN]
        by_cases h : y ∈ D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one,
            Real.norm_of_nonneg (hp.nonneg hs.1 x y)]
        · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
          exact hp.nonneg hs.1 x y
      · refine (ae_restrict_iff' hD.isOpen.measurableSet).mpr (ae_of_all _ fun y hyD ↦ ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hyB : y ∈ D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) :=
          ⟨hyD, by rw [Metric.mem_ball, dist_zero_right]; exact hN.trans_le (Nat.cast_le.mpr hn)⟩
        dsimp only [fN]; rw [Set.indicator_of_mem hyB, Pi.one_apply, mul_one]
    have hmeas_gn : ∀ n : ℕ, Measurable (fun s ↦ ∫ y in D, pD D s x y * fN n y) := fun n ↦ by
      have hj : Measurable (Function.uncurry (fun s y ↦ pD D s x y * fN n y)) :=
        (hp.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
          ((measurable_const.indicator
            (hD.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet)).comp measurable_snd)
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    have houter_lim : Tendsto (fun n : ℕ ↦ vN n x) atTop
        (nhds (t⁻¹ * ∫ s in Ioc 0 t, survivalProb (pD D) D s x volume)) := by
      have hv_eq : ∀ n : ℕ, vN n x = t⁻¹ * ∫ s in Ioc 0 t, ∫ y in D, pD D s x y * fN n y :=
        fun n ↦ by dsimp only [vN]; rw [timeAvgKilled_of_mem pD hxD]
      simp_rw [hv_eq]
      refine (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hmeas_gn n).aestronglyMeasurable) (integrableOn_const (by simp))
        (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hinner_lim))).const_mul t⁻¹
      have hnn : 0 ≤ ∫ y in D, pD D s x y * fN n y :=
        setIntegral_nonneg hD.isOpen.measurableSet fun y _ ↦
          mul_nonneg (hp.nonneg hs.1 x y) (by
            dsimp only [fN]; by_cases h : y ∈ D ∩ Metric.ball 0 (n : ℝ) <;> simp [h])
      rw [Real.norm_of_nonneg hnn]
      have hle : ∫ y in D, pD D s x y * fN n y ≤ ∫ y in D, pD D s x y :=
        setIntegral_mono_on
          ((hp.integrableOn hs.1 x).mono'
            ((hp.integrableOn hs.1 x).1.mul
              (measurable_const.indicator
                (hD.isOpen.measurableSet.inter
                  Metric.isOpen_ball.measurableSet)).aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by
              dsimp only [fN]; by_cases h : y ∈ D ∩ Metric.ball 0 (n : ℝ)
              · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one,
                  Real.norm_of_nonneg (hp.nonneg hs.1 x y)]
              · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]; exact hp.nonneg hs.1 x y))
          (hp.integrableOn hs.1 x) hD.isOpen.measurableSet fun y _ ↦ by
            dsimp only [fN]; by_cases h : y ∈ D ∩ Metric.ball 0 (n : ℝ)
            · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
            · rw [Set.indicator_of_notMem h, mul_zero]; exact hp.nonneg hs.1 x y
      exact hle.trans (by simpa [survivalProb_apply] using hp.survivalProb_le_one hs.1 x)
    have havg_le_w : t⁻¹ * ∫ s in Ioc 0 t, survivalProb (pD D) D s x volume ≤ w x :=
      le_of_tendsto houter_lim (Eventually.of_forall hxn)
    have hsurv_int : IntegrableOn (fun s ↦ survivalProb (pD D) D s x volume) (Ioc 0 t) volume := by
      have hmeas_s : Measurable (fun s ↦ survivalProb (pD D) D s x volume) := by
        have heq : (fun s ↦ survivalProb (pD D) D s x volume) = fun s ↦ ∫ y in D, pD D s x y :=
          funext fun s ↦ survivalProb_apply _ _ _ _ _
        rw [heq]
        have hj : Measurable (Function.uncurry (fun s y ↦ pD D s x y)) :=
          hp.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hmeas_s.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      rw [survivalProb_apply, Real.norm_of_nonneg
        (setIntegral_nonneg hD.isOpen.measurableSet fun y _ ↦ hp.nonneg hs.1 x y)]
      simpa [survivalProb_apply] using hp.survivalProb_le_one hs.1 x
    have hanti := survivalProb_antitoneOn hsys hD.isOpen x
    have hle_avg : survivalProb (pD D) D t x volume ≤
        t⁻¹ * ∫ s in Ioc 0 t, survivalProb (pD D) D s x volume := by
      have h1 : ∫ _s in Ioc (0 : ℝ) t, survivalProb (pD D) D t x volume ≤
          ∫ s in Ioc 0 t, survivalProb (pD D) D s x volume :=
        setIntegral_mono_on (integrableOn_const (by simp)) hsurv_int measurableSet_Ioc
          fun s hs ↦ hanti hs.1 ht hs.2
      rw [setIntegral_const, smul_eq_mul] at h1
      have hvol : (volume : Measure ℝ).real (Ioc (0 : ℝ) t) = t := by
        simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal ht.le]
      rw [hvol] at h1
      calc survivalProb (pD D) D t x volume
          = t⁻¹ * (t * survivalProb (pD D) D t x volume) := by
            rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        _ ≤ t⁻¹ * ∫ s in Ioc 0 t, survivalProb (pD D) D s x volume :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
    exact hle_avg.trans havg_le_w
  exact ae_le_to_forall_of_lsc_continuous hW.isOpen
    ((lowerSemicontinuousOn_survivalProb hsys hD.isOpen ht).mono hW_sub) hw_cont hsurv_ae

/-- **Pointwise lower survival comparison via a barrier**: on bounded open sets $W \subseteq U$
(both satisfying `HasLocalInwardTranslation`), if $p_U(t, \cdot, \cdot)$ is uniformly bounded on
$U \times U$ and $w \in \mathcal{F}(\mathbb{R}^d)$ is continuous on $W$, bounded above on $W$,
nonpositive outside $U$, $\le P_{2t}^U 1$ on $U \setminus W$, and satisfies
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, \varphi) \le 0$ for all nonnegative
$\varphi \in C_c^{\mathrm{Lip}}(W)$, then $w(x) \le P_t^U 1(x)$ for every $x \in W$. -/
theorem survivalProb_ge_of_barrier (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {U W : Set (EuclideanSpace ℝ (Fin d))}
    (hU : HasLocalInwardTranslation U) (hU_bdd : Bornology.IsBounded U)
    (hW : HasLocalInwardTranslation W) (hW_sub : W ⊆ U) {t M : ℝ} (ht : 0 < t)
    (hM : ∀ x ∈ U, ∀ y ∈ U, pD U t x y ≤ M)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_cont : ContinuousOn w W)
    {B : ℝ} (hw_bdd : ∀ᵐ x ∂volume, x ∈ W → w x ≤ B)
    (hw_out_U : ∀ᵐ x ∂volume, x ∉ U → w x ≤ 0)
    (hw_U_diff_W : ∀ᵐ x ∂volume, x ∈ U \ W → w x ≤ survivalProb (pD U) U (2 * t) x volume)
    (hw_sub : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ ≤ 0) :
    ∀ x ∈ W, w x ≤ survivalProb (pD U) U t x volume := by
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hW_bdd : Bornology.IsBounded W := hU_bdd.subset hW_sub
  have hW_fin : volume W ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hW_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    exact ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  obtain ⟨hv_dom, hv_nn, hv_zero, hv_ge, hv_le, hv_var⟩ :=
    timeAvgKilled_lower_variational_ge hsys hU hU_bdd ht
  let v : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ t⁻¹ * timeAvgKilled pD U t (2 * t) (U.indicator 1) x
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ w x - v x
  have hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hw_dom hv_dom
  have hu_out : ∀ᵐ x ∂volume, x ∉ W → u x ≤ 0 := by
    filter_upwards [hw_out_U, hw_U_diff_W] with x hxU hxUW hxnotW
    dsimp only [u]
    by_cases hxUmem : x ∈ U
    · linarith [hv_ge x hxUmem, hxUW ⟨hxUmem, hxnotW⟩]
    · linarith [hv_zero x hxUmem, hxU hxUmem]
  have hup_Lp : MemLp (fun x ↦ max (u x) 0) 2 volume := by
    have hmeas : Measurable (fun x ↦ max (u x) 0) := hu_dom.1.max measurable_const
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    set B₀ : ℝ := max B 0
    have hdom : Integrable (W.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ B₀ ^ 2)) volume :=
      (integrable_indicator_iff hW.isOpen.measurableSet).mpr (integrableOn_const hW_fin)
    refine hdom.mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hu_out, hw_bdd] with x hxout hxbdd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hxW : x ∈ W
    · rw [Set.indicator_of_mem hxW]
      have h1 : 0 ≤ max (u x) 0 := le_max_right _ _
      have h2 : max (u x) 0 ≤ B₀ := max_le
        ((sub_le_self (w x) (hv_nn x)).trans ((hxbdd hxW).trans (le_max_left B 0)))
        (le_max_right B 0)
      nlinarith
    · rw [Set.indicator_of_notMem hxW, max_eq_right (hxout hxW), sq, zero_mul]
  have hu_sub : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ x, 0 ≤ φ x) →
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u φ ≤ 0 := by
    intro K φ hφ_supp hφ_W hφ_lip hφ_nn
    have hφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith
      hsys.admissible Set.univ hφ_supp hφ_lip
    have hsplit : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u φ =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ -
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ v φ := by
      have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu_dom hφ_dom
      have h2 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hw_dom hφ_dom
      have h3 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hv_dom hφ_dom
      have hi2 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hw_dom hφ_dom
      have hi3 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hv_dom hφ_dom
      rw [h1, h2, h3, ← integral_sub hi2 hi3]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only [u]; ring
    have h1 := hw_sub hφ_supp hφ_W hφ_lip hφ_nn
    have h2 := hv_var hφ_supp (hφ_W.trans hW_sub) hφ_lip hφ_nn
    linarith
  have hu_le0 := elliptic_comparison_of_hasLocalInwardTranslation hsys.admissible hW hW_bdd
    hu_dom hup_Lp hu_out hu_sub
  have hw_le_surv : ∀ᵐ x ∂volume.restrict W, w x ≤ survivalProb (pD U) U t x volume := by
    refine (ae_restrict_iff' hW.isOpen.measurableSet).mpr ?_
    filter_upwards [hu_le0] with x hx hxW
    have h1 : w x ≤ v x := sub_nonpos.mp hx
    exact h1.trans (hv_le x (hW_sub hxW))
  exact ae_le_to_forall_of_lsc_continuous hW.isOpen hw_cont.lowerSemicontinuousOn
    ((continuousOn_survivalProb_of_bounded hsys hU.isOpen hU_bdd ht hM).mono hW_sub) hw_le_surv

end SemigroupTimeAverage

end ProbabilityTheory
