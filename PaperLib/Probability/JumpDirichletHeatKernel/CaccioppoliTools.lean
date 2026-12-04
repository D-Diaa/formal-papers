module

public import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalPairBounds
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashSobolev
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSobolevScale

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Test-Function Regularity, Cutoff Energy, and Spacetime Integration by Parts

Reusable analytical primitives for nonlocal parabolic Caccioppoli inequalities on Steklov
averages of killed pure-jump Hunt heat kernels.

## Main declarations

* `ProbabilityTheory.measurable_joint_steklovHeatKernel`,
  `ProbabilityTheory.integrableOn_dirichletForm_of_meas_bound`: joint measurability and
  time-integrability of parameterized local Dirichlet forms.
* `ProbabilityTheory.cutoff_comp_regularity`, `ProbabilityTheory.lipschitzWith_radialCutoff_sq`:
  regularity, compact support, and whole-space Dirichlet-domain membership of cutoff compositions.
* `ProbabilityTheory.integral_ball_split_symm`, `ProbabilityTheory.integral_ball_cutoff_sq_bound`,
  `ProbabilityTheory.dirichletForm_doubleBall_le_split`: symmetric ball decompositions and
  double-ball energy upgrades.
* `ProbabilityTheory.steklov_spacetime_ibp`, `ProbabilityTheory.steklov_shifted_degiorgi_ibp`,
  `ProbabilityTheory.ujsTail_continuousOn_and_bounds`: spacetime integration by parts and
  continuity of the UJS exterior tail functional.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section CaccioppoliHelpers

lemma measurable_joint_steklovHeatKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) :
    Measurable ((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovHeatKernel pD D s₀ x_star h q.1 q.2) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ D) := isOpen_Ioi.prod hD
  have hcont := continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : IsOpen ((Ioi (0 : ℝ) ×ˢ D) ∩
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        steklovHeatKernel pD D s₀ x_star h q.1 q.2) ⁻¹' V) :=
    hcont.isOpen_inter_preimage hU hV
  by_cases h0 : (0 : ℝ) ∈ V
  · have hpre : ((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        steklovHeatKernel pD D s₀ x_star h q.1 q.2) ⁻¹' V =
        ((Ioi (0 : ℝ) ×ˢ D) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          steklovHeatKernel pD D s₀ x_star h q.1 q.2) ⁻¹' V) ∪ (Ioi (0 : ℝ) ×ˢ D)ᶜ := by
      ext q; by_cases hq : q ∈ Ioi (0 : ℝ) ×ˢ D <;> simp [hq, h0]
    rw [hpre]
    exact h1.measurableSet.union hU.measurableSet.compl
  · have hpre : ((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        steklovHeatKernel pD D s₀ x_star h q.1 q.2) ⁻¹' V =
        (Ioi (0 : ℝ) ×ˢ D) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          steklovHeatKernel pD D s₀ x_star h q.1 q.2) ⁻¹' V := by
      ext q; by_cases hq : q ∈ Ioi (0 : ℝ) ×ˢ D <;> simp [hq, h0]
    rw [hpre]
    exact h1.measurableSet

lemma integrableOn_dirichletForm_of_meas_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r a b K : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2))
    (hg_dom : ∀ t ∈ Icc a b,
      g t ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r))
    (hg_bd : ∀ t ∈ Icc a b,
      nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) (g t) (g t) ≤ K) :
    IntegrableOn (fun t ↦
      nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) (g t) (g t))
      (Icc a b) volume := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hprod_m : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (g p.1 p.2.1 - g p.1 p.2.2) ^ 2 * stableLikeJumpKernel β α ψ κ p.2.1 p.2.2) :=
    (((hg_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hg_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const 2).mul
      (hJ_meas.comp measurable_snd)
  have hint_sm : StronglyMeasurable (fun t ↦
      ∫ q in Metric.ball x₀ r ×ˢ Metric.ball x₀ r,
        (g t q.1 - g t q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) :=
    hprod_m.stronglyMeasurable.integral_prod_right'
  have hEq : EqOn (fun t ↦ nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) (g t) (g t))
      (fun t ↦ ∫ q in Metric.ball x₀ r ×ˢ Metric.ball x₀ r,
        (g t q.1 - g t q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume))
      (Icc a b) := fun t ht ↦ by
    dsimp only
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff (hg_dom t ht) (hg_dom t ht)]
    exact setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet) fun q _ ↦ by ring
  refine (integrableOn_const (C := K) measure_Icc_lt_top.ne).mono'
    (hint_sm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc
      fun t ht ↦ (hEq ht).symm)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff _ _)]
  exact hg_bd t ht

lemma cutoff_mem_dirichletDomain_univ {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₂ : ℝ} {L : ℝ≥0}
    {ψ_cut : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcut_lip : LipschitzWith L ψ_cut)
    (hcut_bd : ∀ x, 0 ≤ ψ_cut x ∧ ψ_cut x ≤ 1)
    (hcut_zero : ∀ x, x ∉ Metric.ball x₀ r₂ → ψ_cut x = 0) :
    ψ_cut ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  obtain ⟨C_cut, _, hcut_e⟩ := exists_cutoff_energy_bound hadm
  refine ⟨hcut_lip.continuous.measurable, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (ψ_cut q.1 - ψ_cut q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hg_m : Measurable g :=
    (((hcut_lip.continuous.measurable.comp measurable_fst).sub
      (hcut_lip.continuous.measurable.comp measurable_snd)).pow_const 2).mul hJ_meas
  have hg_nn : ∀ q, 0 ≤ g q := fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
  have hBU : IntegrableOn g (Metric.ball x₀ r₂ ×ˢ Set.univ) (volume.prod volume) := by
    refine ⟨hg_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn), ← Measure.prod_restrict,
      lintegral_prod (fun q ↦ ENNReal.ofReal (g q))
        (ENNReal.measurable_ofReal.comp hg_m).aemeasurable]
    let M₀ : ℝ := C_cut * (1 + ((L : ℝ) * 1) ^ 2) / stableLikeScale β α 1
    calc ∫⁻ x in Metric.ball x₀ r₂, ∫⁻ y in Set.univ, ENNReal.ofReal (g (x, y))
        ≤ ∫⁻ _x in Metric.ball x₀ r₂, ENNReal.ofReal M₀ := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun x _ ↦ ?_)
          obtain ⟨hi, hle⟩ := hcut_e hcut_lip hcut_bd x zero_lt_one
          rw [Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y ↦ hg_nn (x, y))]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal M₀ * volume (Metric.ball x₀ r₂) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hCB : IntegrableOn g ((Metric.ball x₀ r₂)ᶜ ×ˢ Metric.ball x₀ r₂) (volume.prod volume) := by
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hpre : (Metric.ball x₀ r₂)ᶜ ×ˢ Metric.ball x₀ r₂ =
        Prod.swap ⁻¹' (Metric.ball x₀ r₂ ×ˢ (Metric.ball x₀ r₂)ᶜ) := by ext ⟨x, y⟩; simp
    have hswap : IntegrableOn (g ∘ Prod.swap) ((Metric.ball x₀ r₂)ᶜ ×ˢ Metric.ball x₀ r₂)
        (volume.prod volume) := by
      rw [hpre]
      exact (hmp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr
        (hBU.mono_set (Set.prod_mono Subset.rfl (subset_univ _)))
    refine hswap.congr_fun (fun q _ ↦ ?_)
      (Metric.isOpen_ball.measurableSet.compl.prod Metric.isOpen_ball.measurableSet)
    dsimp only [Function.comp_apply, Prod.swap, g]
    rw [hJ_symm q.2 q.1]; ring
  have hCC :
      IntegrableOn g ((Metric.ball x₀ r₂)ᶜ ×ˢ (Metric.ball x₀ r₂)ᶜ) (volume.prod volume) := by
    refine (integrableOn_zero (s := (Metric.ball x₀ r₂)ᶜ ×ˢ (Metric.ball x₀ r₂)ᶜ)
      (μ := volume.prod volume)).congr_fun (fun q hq ↦ ?_)
      (Metric.isOpen_ball.measurableSet.compl.prod Metric.isOpen_ball.measurableSet.compl)
    dsimp only [g]
    rw [hcut_zero q.1 hq.1, hcut_zero q.2 hq.2, sub_self, zero_pow two_ne_zero, zero_mul]
  have hunion : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ =
      (Metric.ball x₀ r₂ ×ˢ Set.univ) ∪
        (((Metric.ball x₀ r₂)ᶜ ×ˢ Metric.ball x₀ r₂) ∪
          ((Metric.ball x₀ r₂)ᶜ ×ˢ (Metric.ball x₀ r₂)ᶜ)) := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ Metric.ball x₀ r₂ <;> by_cases hy : y ∈ Metric.ball x₀ r₂ <;> simp [hx, hy]
  rw [hunion]
  exact hBU.union (hCB.union hCC)

/-- Continuity, compact support, and whole-space Dirichlet-domain membership for products
$\psi_{\mathrm{cut}}(x)\,f(u_h(t, x))$ with a Lipschitz cutoff $\psi_{\mathrm{cut}}$ and a
Lipschitz bounded map $f$ on $[0, M]$. -/
lemma cutoff_comp_regularity {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₂ R : ℝ}
    (_hr₂ : 0 < r₂) (hr₂R : r₂ < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t M Lf Mf : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    (hLf : 0 ≤ Lf) (_hMf : 0 ≤ Mf)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    (hu_le : ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M)
    {L_c : ℝ≥0} {ψ_cut : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcut_lip : LipschitzWith L_c ψ_cut)
    (hcut_bd : ∀ x, 0 ≤ ψ_cut x ∧ ψ_cut x ≤ 1)
    (hcut_zero : ∀ x, x ∉ Metric.ball x₀ r₂ → ψ_cut x = 0)
    {f : ℝ → ℝ}
    (hf_lip : ∀ a ∈ Icc 0 M, ∀ b ∈ Icc 0 M, |f a - f b| ≤ Lf * |a - b|)
    (hf_bd : ∀ a ∈ Icc 0 M, |f a| ≤ Mf) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ψ_cut x * f (steklovHeatKernel pD D s₀ x_star h t x)
    Continuous φ ∧
      φ ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ ∧
      tsupport φ ⊆ Metric.ball x₀ ((r₂ + R) / 2) := by
  intro φ
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hadm := hsys.admissible
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  let u : EuclideanSpace ℝ (Fin d) → ℝ := steklovHeatKernel pD D s₀ x_star h t
  have hu_nn : ∀ x, 0 ≤ u x := steklovHeatKernel_nonneg hpD hs₀ hh ht x_star
  have hu_mem : ∀ x, u x ∈ Icc 0 M := fun x ↦ ⟨hu_nn x, hu_le x⟩
  have hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψp κ D :=
    steklovHeatKernel_mem_dirichletDomain hsys hD hs₀ hh ht hx_star
  have hu_cont : ContinuousOn u D :=
    (continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩
  have hf_cont : ContinuousOn f (Icc 0 M) := by
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (Lf + 1), div_pos hε (by linarith), fun b hb hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |f b - f a| ≤ Lf * |b - a| := hf_lip b hb a ha
      _ < (Lf + 1) * (ε / (Lf + 1)) := by
          have h1 : Lf * |b - a| ≤ (Lf + 1) * |b - a| := by nlinarith [abs_nonneg (b - a)]
          exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hdist (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hφ_zero : ∀ x, x ∉ Metric.ball x₀ r₂ → φ x = 0 := fun x hx ↦ by
    dsimp only [φ]; rw [hcut_zero x hx, zero_mul]
  have hsupp_sub : tsupport φ ⊆ Metric.ball x₀ ((r₂ + R) / 2) := by
    have h1 : Function.support φ ⊆ Metric.closedBall x₀ r₂ := fun x hx ↦ by
      by_contra hnot
      exact hx (hφ_zero x fun hmem ↦ hnot (Metric.ball_subset_closedBall hmem))
    exact (closure_minimal h1 Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Metric.ball x₀ R
    · have hu_at : ContinuousAt u x := hu_cont.continuousAt (hD.mem_nhds (hball hx))
      have hfu_at : ContinuousAt (fun y ↦ f (u y)) x := by
        have hcomp : ContinuousOn (f ∘ u) D := hf_cont.comp hu_cont (fun y _ ↦ hu_mem y)
        exact hcomp.continuousAt (hD.mem_nhds (hball hx))
      exact hcut_lip.continuous.continuousAt.mul hfu_at
    · have hopen : IsOpen (Metric.closedBall x₀ r₂)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hx_mem : x ∈ (Metric.closedBall x₀ r₂)ᶜ := fun hmem ↦
        hx (Metric.closedBall_subset_ball hr₂R hmem)
      have hev : φ =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        exact hφ_zero y fun hm ↦ hy (Metric.ball_subset_closedBall hm)
      exact continuousAt_const.congr hev.symm
  have hcut_dom := cutoff_mem_dirichletDomain_univ hadm hcut_lip hcut_bd hcut_zero
  have hφ_dom_D : φ ∈ nonlocalEuclideanDirichletDomain β α ψp κ D := by
    refine ⟨hφ_cont.measurable, ?_⟩
    have hdom_rhs : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (2 * Lf ^ 2) * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) +
        (2 * Mf ^ 2) * ((ψ_cut q.1 - ψ_cut q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (D ×ˢ D) (volume.prod volume) :=
      (hu_dom.2.const_mul _).add
        ((hcut_dom.2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))).const_mul _)
    refine hdom_rhs.mono'
      ((((hφ_cont.measurable.comp measurable_fst).sub
        (hφ_cont.measurable.comp measurable_snd)).pow_const 2).mul hJ_meas).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hJ := hJ_nn q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
    have hdiff : |φ q.1 - φ q.2| ≤ Lf * |u q.1 - u q.2| + Mf * |ψ_cut q.1 - ψ_cut q.2| := by
      have hid : φ q.1 - φ q.2 = ψ_cut q.1 * (f (u q.1) - f (u q.2)) +
          (ψ_cut q.1 - ψ_cut q.2) * f (u q.2) := by dsimp only [φ]; ring
      rw [hid]
      have h1 : |ψ_cut q.1 * (f (u q.1) - f (u q.2))| ≤ Lf * |u q.1 - u q.2| := by
        rw [abs_mul, abs_of_nonneg (hcut_bd q.1).1]
        calc ψ_cut q.1 * |f (u q.1) - f (u q.2)|
            ≤ 1 * |f (u q.1) - f (u q.2)| :=
              mul_le_mul_of_nonneg_right (hcut_bd q.1).2 (abs_nonneg _)
          _ = |f (u q.1) - f (u q.2)| := one_mul _
          _ ≤ Lf * |u q.1 - u q.2| := hf_lip _ (hu_mem q.1) _ (hu_mem q.2)
      have h2 : |(ψ_cut q.1 - ψ_cut q.2) * f (u q.2)| ≤ Mf * |ψ_cut q.1 - ψ_cut q.2| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd _ (hu_mem q.2)) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hsq : (φ q.1 - φ q.2) ^ 2 ≤
        2 * Lf ^ 2 * (u q.1 - u q.2) ^ 2 + 2 * Mf ^ 2 * (ψ_cut q.1 - ψ_cut q.2) ^ 2 := by
      have hsq1 : (φ q.1 - φ q.2) ^ 2 ≤
          (Lf * |u q.1 - u q.2| + Mf * |ψ_cut q.1 - ψ_cut q.2|) ^ 2 := by
        rw [← sq_abs (φ q.1 - φ q.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have hsq2 : (Lf * |u q.1 - u q.2| + Mf * |ψ_cut q.1 - ψ_cut q.2|) ^ 2 ≤
          2 * (Lf * |u q.1 - u q.2|) ^ 2 + 2 * (Mf * |ψ_cut q.1 - ψ_cut q.2|) ^ 2 := by
        nlinarith [sq_nonneg (Lf * |u q.1 - u q.2| - Mf * |ψ_cut q.1 - ψ_cut q.2|)]
      have h3 : (Lf * |u q.1 - u q.2|) ^ 2 = Lf ^ 2 * (u q.1 - u q.2) ^ 2 := by
        rw [mul_pow, sq_abs]
      have h4 : (Mf * |ψ_cut q.1 - ψ_cut q.2|) ^ 2 = Mf ^ 2 * (ψ_cut q.1 - ψ_cut q.2) ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    calc (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ≤ (2 * Lf ^ 2 * (u q.1 - u q.2) ^ 2 + 2 * Mf ^ 2 * (ψ_cut q.1 - ψ_cut q.2) ^ 2) *
            stableLikeJumpKernel β α ψp κ q.1 q.2 := mul_le_mul_of_nonneg_right hsq hJ
      _ = 2 * Lf ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) +
          2 * Mf ^ 2 * ((ψ_cut q.1 - ψ_cut q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) := by
          ring
  have hφ2 : Integrable (fun x ↦ φ x ^ 2) volume := by
    have hcomp : HasCompactSupport (fun x ↦ φ x ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) fun x hx ↦ by
        by_contra hnot
        have : φ x = 0 := hφ_zero x fun hm ↦ hnot (Metric.ball_subset_closedBall hm)
        exact hx (by simp [this])
    exact (hφ_cont.pow 2).integrable_of_hasCompactSupport hcomp
  refine ⟨hφ_cont,
    mem_dirichletDomain_univ_of_compactSupport_subset hadm hD hr₂R hball hφ_dom_D hφ_zero hφ2,
    hsupp_sub⟩

lemma lipschitzWith_radialCutoff_sq {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (h : r₁ < r₂) :
    LipschitzWith ⟨2 * (r₂ - r₁)⁻¹, mul_nonneg zero_le_two (inv_nonneg.mpr (sub_pos.mpr h).le)⟩
      (fun x ↦ jphRadialCut x₀ r₁ r₂ x ^ 2) := by
  have hlip := lipschitzWith_radialCutoff x₀ h
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (jphRadialCut x₀ r₁ r₂ x ^ 2) (jphRadialCut x₀ r₁ r₂ y ^ 2) ≤
    2 * (r₂ - r₁)⁻¹ * dist x y
  rw [Real.dist_eq, show jphRadialCut x₀ r₁ r₂ x ^ 2 - jphRadialCut x₀ r₁ r₂ y ^ 2 =
      (jphRadialCut x₀ r₁ r₂ x + jphRadialCut x₀ r₁ r₂ y) *
        (jphRadialCut x₀ r₁ r₂ x - jphRadialCut x₀ r₁ r₂ y) by ring, abs_mul]
  have hsum : |jphRadialCut x₀ r₁ r₂ x + jphRadialCut x₀ r₁ r₂ y| ≤ 2 := by
    have hx := radialCutoff_bounds x₀ r₁ r₂ x
    have hy := radialCutoff_bounds x₀ r₁ r₂ y
    rw [abs_of_nonneg (by linarith)]; linarith
  have hdiff : |jphRadialCut x₀ r₁ r₂ x - jphRadialCut x₀ r₁ r₂ y| ≤ (r₂ - r₁)⁻¹ * dist x y := by
    have := hlip.dist_le_mul x y
    rwa [Real.dist_eq] at this
  calc |jphRadialCut x₀ r₁ r₂ x + jphRadialCut x₀ r₁ r₂ y| *
        |jphRadialCut x₀ r₁ r₂ x - jphRadialCut x₀ r₁ r₂ y|
      ≤ 2 * ((r₂ - r₁)⁻¹ * dist x y) := mul_le_mul hsum hdiff (abs_nonneg _) zero_le_two
    _ = 2 * (r₂ - r₁)⁻¹ * dist x y := by ring

/-- Symmetric split of a whole-space product integral around a measurable set $B$ when the
integrand vanishes on $B^c \times B^c$. -/
lemma integral_ball_split_symm {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_int : Integrable F (volume.prod volume))
    (hF_symm : ∀ x y, F (y, x) = F (x, y))
    (hF_zero : ∀ x ∈ Bᶜ, ∀ y ∈ Bᶜ, F (x, y) = 0) :
    ∫ q, F q ∂(volume.prod volume) =
      (∫ q in B ×ˢ B, F q ∂(volume.prod volume)) +
        2 * ∫ q in B ×ˢ Bᶜ, F q ∂(volume.prod volume) := by
  have hswap_eq : ∫ q in Bᶜ ×ˢ B, F q ∂(volume.prod volume) =
      ∫ q in B ×ˢ Bᶜ, F q ∂(volume.prod volume) := by
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hpre : Bᶜ ×ˢ B = Prod.swap ⁻¹' (B ×ˢ Bᶜ) := by ext ⟨x, y⟩; simp
    calc ∫ q in Bᶜ ×ˢ B, F q ∂(volume.prod volume)
        = ∫ q in Bᶜ ×ˢ B, F (Prod.swap q) ∂(volume.prod volume) :=
          setIntegral_congr_fun (hB.compl.prod hB) fun q _ ↦ (hF_symm q.1 q.2).symm
      _ = ∫ q in B ×ˢ Bᶜ, F q ∂(volume.prod volume) := by
          rw [hpre]
          exact hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F _
  have hCC : ∫ q in Bᶜ ×ˢ Bᶜ, F q ∂(volume.prod volume) = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    exact ae_of_all _ fun q hq ↦ hF_zero q.1 hq.1 q.2 hq.2
  have hunion : (Set.univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      ((B ×ˢ B) ∪ (B ×ˢ Bᶜ)) ∪ ((Bᶜ ×ˢ B) ∪ (Bᶜ ×ˢ Bᶜ)) := by
    ext ⟨x, y⟩; by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  have hd1 : Disjoint (B ×ˢ B) (B ×ˢ Bᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hd2 : Disjoint (Bᶜ ×ˢ B) (Bᶜ ×ˢ Bᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hd3 : Disjoint ((B ×ˢ B) ∪ (B ×ˢ Bᶜ)) ((Bᶜ ×ˢ B) ∪ (Bᶜ ×ˢ Bᶜ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact h2.1 h1.1
  rw [← setIntegral_univ, hunion,
    setIntegral_union hd3 ((hB.compl.prod hB).union (hB.compl.prod hB.compl))
      (hF_int.integrableOn) (hF_int.integrableOn),
    setIntegral_union hd1 (hB.prod hB.compl) hF_int.integrableOn hF_int.integrableOn,
    setIntegral_union hd2 (hB.compl.prod hB.compl) hF_int.integrableOn hF_int.integrableOn,
    hswap_eq, hCC]
  ring

/-- Uniform cutoff-energy product integral bound on $B(x_0, \rho) \times \mathbb{R}^d$. -/
lemma integral_ball_cutoff_sq_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_cut : ℝ}
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
          ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
            C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_lip : LipschitzWith L η) (hη_bd : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ r_step Mf : ℝ} (hr_step : 0 < r_step)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x ∈ Metric.ball x₀ ρ, 0 ≤ f x) (hf_le : ∀ x ∈ Metric.ball x₀ ρ, f x ≤ Mf) :
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f q.1 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Set.univ) (volume.prod volume) ∧
    ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
        f q.1 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) ≤
      (C_cut * (1 + ((L : ℝ) * r_step) ^ 2) / stableLikeScale β α r_step) *
        ∫ x in Metric.ball x₀ ρ, f x := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    f q.1 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hF_m : Measurable F :=
    ((hf_m.comp measurable_fst).mul
      (((hη_lip.continuous.measurable.comp measurable_fst).sub
        (hη_lip.continuous.measurable.comp measurable_snd)).pow_const 2)).mul hJ_meas
  let K : ℝ := C_cut * (1 + ((L : ℝ) * r_step) ^ 2) / stableLikeScale β α r_step
  have hF_int : IntegrableOn F (Metric.ball x₀ ρ ×ˢ Set.univ) (volume.prod volume) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem
      (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)
      fun q hq ↦ mul_nonneg (mul_nonneg (hf_nn q.1 hq.1) (sq_nonneg _)) (hJ_nn q.1 q.2)),
      ← Measure.prod_restrict,
      lintegral_prod (fun q ↦ ENNReal.ofReal (F q))
        (ENNReal.measurable_ofReal.comp hF_m).aemeasurable]
    calc ∫⁻ x in Metric.ball x₀ ρ, ∫⁻ y in Set.univ, ENNReal.ofReal (F (x, y))
        ≤ ∫⁻ _x in Metric.ball x₀ ρ, ENNReal.ofReal (Mf * K) := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun x hx ↦ ?_)
          obtain ⟨hi, hle⟩ := hcut_e hη_lip hη_bd x hr_step
          have hhi : Integrable (fun y ↦ F (x, y)) volume :=
            (hi.const_mul (f x)).congr (ae_of_all _ fun y ↦ by dsimp only [F]; ring)
          rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hhi
            (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg (hf_nn x hx) (sq_nonneg _)) (hJ_nn x y))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpull : ∫ y, F (x, y) =
              f x * ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [F]; ring)
          rw [hpull]
          have hnn_int : 0 ≤ ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y :=
            integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hJ_nn x y)
          exact mul_le_mul (hf_le x hx) hle hnn_int (le_trans (hf_nn x hx) (hf_le x hx))
      _ = ENNReal.ofReal (Mf * K) * volume (Metric.ball x₀ ρ) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  refine ⟨hF_int, ?_⟩
  have hF_prod : Integrable F ((volume.restrict (Metric.ball x₀ ρ)).prod volume) := by
    have : (volume.restrict (Metric.ball x₀ ρ)).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        (volume.prod volume).restrict (Metric.ball x₀ ρ ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rwa [this]
  have hrew : ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ, F q ∂(volume.prod volume) =
      ∫ x in Metric.ball x₀ ρ, ∫ y, F (x, y) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact integral_prod F hF_prod
  rw [hrew]
  have hf_int : IntegrableOn f (Metric.ball x₀ ρ) volume :=
    (integrableOn_const (C := Mf) measure_ball_lt_top.ne).mono' hf_m.aestronglyMeasurable
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Real.norm_of_nonneg (hf_nn x hx)]; exact hf_le x hx)
  rw [← integral_const_mul]
  refine setIntegral_mono_on hF_prod.integral_prod_left (hf_int.const_mul K)
    Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
  obtain ⟨_, hle⟩ := hcut_e hη_lip hη_bd x hr_step
  have hpull : ∫ y, F (x, y) = f x * ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [F]; ring)
  rw [hpull, mul_comm K (f x)]
  exact mul_le_mul_of_nonneg_left hle (hf_nn x hx)

/-- Upgrading a local ball energy $\iint_{B_\rho \times B_\rho} (g(x)-g(y))^2 J(x,y)$ to the
double-ball Dirichlet form $\mathcal{E}_{B(x_0, 2 r')}(g, g)$ required by
`exists_parabolic_sobolev` when $g$ vanishes outside $B(x_0, r')$ ($0 < r' < \rho$). -/
lemma dirichletForm_doubleBall_le_split {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail : ℝ}
    (htail : ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
        ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
          C_tail / stableLikeScale β α r)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r' ρ Mg : ℝ} (hr'ρ : r' < ρ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_dom : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hg_zero : ∀ x, x ∉ Metric.ball x₀ r' → g x = 0)
    (hg_le : ∀ x, |g x| ≤ Mg) :
    nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g g ≤
      (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
          (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) +
        (2 * C_tail / stableLikeScale β α (ρ - r')) * ∫ x in Metric.ball x₀ r', g x ^ 2 := by
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hF_int : Integrable F (volume.prod volume) := by
    rw [← integrableOn_univ]
    simpa only [Set.univ_prod_univ] using hg_dom.2
  have hg_dom_2r : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r')) :=
    ⟨hg_dom.1, hg_dom.2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))⟩
  have hE_le : nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g g ≤
      ∫ q, F q ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hg_dom_2r hg_dom_2r]
    have hEq_b : ∫ q in Metric.ball x₀ (2 * r') ×ˢ Metric.ball x₀ (2 * r'),
          (g q.1 - g q.2) * (g q.1 - g q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) =
        ∫ q in Metric.ball x₀ (2 * r') ×ˢ Metric.ball x₀ (2 * r'), F q ∂(volume.prod volume) :=
      setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
        fun q _ ↦ by dsimp only [F]; ring
    rw [hEq_b]
    exact (setIntegral_mono_set hF_int.integrableOn
      (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))
      (subset_univ _).eventuallySubset).trans_eq setIntegral_univ
  have hsplit : ∫ q, F q ∂(volume.prod volume) =
      (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume)) +
        2 * ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) :=
    integral_ball_split_symm Metric.isOpen_ball.measurableSet hF_int
      (fun x y ↦ by dsimp only [F]; rw [hJ_symm y x]; ring)
      (fun x hx y hy ↦ by
        have hx' : x ∉ Metric.ball x₀ r' := fun hm ↦ hx (Metric.ball_subset_ball hr'ρ.le hm)
        have hy' : y ∉ Metric.ball x₀ r' := fun hm ↦ hy (Metric.ball_subset_ball hr'ρ.le hm)
        dsimp only [F]; rw [hg_zero x hx', hg_zero y hy', sub_self, zero_pow two_ne_zero, zero_mul])
  have hext : ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) ≤
      (C_tail / stableLikeScale β α (ρ - r')) * ∫ x in Metric.ball x₀ r', g x ^ 2 := by
    have hsub_eq : ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) =
        ∫ q in Metric.ball x₀ r' ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) := by
      have hdisj : Disjoint (Metric.ball x₀ r' ×ˢ (Metric.ball x₀ ρ)ᶜ)
          ((Metric.ball x₀ ρ \ Metric.ball x₀ r') ×ˢ (Metric.ball x₀ ρ)ᶜ) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1
      have hunion : Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ =
          (Metric.ball x₀ r' ×ˢ (Metric.ball x₀ ρ)ᶜ) ∪
            ((Metric.ball x₀ ρ \ Metric.ball x₀ r') ×ˢ (Metric.ball x₀ ρ)ᶜ) := by
        ext ⟨x, y⟩
        simp only [mem_prod, mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨hx, hy⟩
          by_cases hxr : x ∈ Metric.ball x₀ r'
          · exact Or.inl ⟨hxr, hy⟩
          · exact Or.inr ⟨⟨hx, hxr⟩, hy⟩
        · rintro (⟨hxr, hy⟩ | ⟨⟨hx, _⟩, hy⟩)
          · exact ⟨Metric.ball_subset_ball hr'ρ.le hxr, hy⟩
          · exact ⟨hx, hy⟩
      rw [hunion, setIntegral_union hdisj
        ((Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).prod
          Metric.isOpen_ball.measurableSet.compl)
        hF_int.integrableOn hF_int.integrableOn]
      have hzero : ∫ q in (Metric.ball x₀ ρ \ Metric.ball x₀ r') ×ˢ (Metric.ball x₀ ρ)ᶜ,
          F q ∂(volume.prod volume) = 0 :=
        setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun q hq ↦ by
          have hy' : q.2 ∉ Metric.ball x₀ r' := fun hm ↦ hq.2 (Metric.ball_subset_ball hr'ρ.le hm)
          dsimp only [F]
          rw [hg_zero q.1 hq.1.2, hg_zero q.2 hy', sub_self, zero_pow two_ne_zero, zero_mul])
      rw [hzero, add_zero]
    rw [hsub_eq]
    have hF_prod : Integrable F
        ((volume.restrict (Metric.ball x₀ r')).prod (volume.restrict (Metric.ball x₀ ρ)ᶜ)) := by
      rw [Measure.prod_restrict]; exact hF_int.integrableOn
    rw [← Measure.prod_restrict, integral_prod F hF_prod]
    have hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball x₀ r') volume :=
      (integrableOn_const (C := Mg ^ 2) measure_ball_lt_top.ne).mono'
        (hg_dom.1.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_le x) 2)
    rw [← integral_const_mul]
    refine setIntegral_mono_on hF_prod.integral_prod_left (hg2_int.const_mul _)
      Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    obtain ⟨ht_int, ht_le⟩ := htail x (sub_pos.mpr hr'ρ)
    have hsub_c : (Metric.ball x₀ ρ)ᶜ ⊆ (Metric.ball x (ρ - r'))ᶜ := fun y hy hmem ↦ by
      apply hy
      rw [Metric.mem_ball] at hx hmem ⊢
      linarith [dist_triangle y x x₀]
    have hrow_eq : ∫ y in (Metric.ball x₀ ρ)ᶜ, F (x, y) =
        g x ^ 2 * ∫ y in (Metric.ball x₀ ρ)ᶜ, stableLikeJumpKernel β α ψ κ x y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet.compl fun y hy ↦ ?_
      have hy' : y ∉ Metric.ball x₀ r' := fun hm ↦ hy (Metric.ball_subset_ball hr'ρ.le hm)
      dsimp only [F]; rw [hg_zero y hy', sub_zero]
    rw [hrow_eq, mul_comm (C_tail / stableLikeScale β α (ρ - r')) (g x ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
      hsub_c.eventuallySubset).trans ht_le
  have hmul2 : 2 * (C_tail / stableLikeScale β α (ρ - r') *
        ∫ x in Metric.ball x₀ r', g x ^ 2) =
      (2 * C_tail / stableLikeScale β α (ρ - r')) * ∫ x in Metric.ball x₀ r', g x ^ 2 := by ring
  linarith

/-- Spacetime integration by parts for smooth compositions $t \mapsto \chi(t)\,G(u_h(t, x) +
\varepsilon)$ integrated against $\eta(x)^2$ over $[t_1, t_2] \times B(x_0, \rho)$. -/
lemma steklov_spacetime_ibp {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ R : ℝ}
    (hρR : ρ < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t₁ t₂ ε : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : Continuous η)
    {χ χ' G G' : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc t₁ t₂, HasDerivAt χ (χ' t) t) (hχ'_cont : ContinuousOn χ' (Icc t₁ t₂))
    (hG : ∀ y > 0, HasDerivAt G (G' y) y) (hG'_cont : ContinuousOn G' (Ioi 0)) :
    ∫ t in Icc t₁ t₂, χ t * (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * G' (steklovHeatKernel pD D s₀ x_star h t x + ε) *
          steklovTimeDeriv pD D s₀ x_star h t x) =
      χ t₂ * (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * G (steklovHeatKernel pD D s₀ x_star h t₂ x + ε)) -
      χ t₁ * (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * G (steklovHeatKernel pD D s₀ x_star h t₁ x + ε)) -
      ∫ t in Icc t₁ t₂, χ' t * (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * G (steklovHeatKernel pD D s₀ x_star h t x + ε)) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc t₁ t₂ ×ˢ Metric.closedBall x₀ ρ
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ht₁ hq.1.1, hball (Metric.closedBall_subset_ball hρR hq.2)⟩
  have hB_sub : Icc t₁ t₂ ×ˢ Metric.ball x₀ ρ ⊆ K :=
    Set.prod_mono Subset.rfl Metric.ball_subset_closedBall
  have hχ_cont : ContinuousOn χ (Icc t₁ t₂) := fun t ht ↦ (hχ t ht).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (Ioi 0) := fun y hy ↦ (hG y hy).continuousAt.continuousWithinAt
  let w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    steklovHeatKernel pD D s₀ x_star h q.1 q.2 + ε
  have hw_cont : ContinuousOn w K :=
    ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add continuousOn_const
  have hw_pos : ∀ q ∈ K, 0 < w q := fun q hq ↦ by
    have := steklovHeatKernel_nonneg hpD hs₀ hh (lt_of_lt_of_le ht₁ hq.1.1) x_star q.2
    dsimp only [w]; linarith
  have hdu_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovTimeDeriv pD D s₀ x_star h q.1 q.2) K :=
    (continuousOn_steklovTimeDeriv hsys hD hs₀ hh hx_star).mono hK_sub
  let F1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    χ q.1 * (η q.2 ^ 2 * G' (w q) * steklovTimeDeriv pD D s₀ x_star h q.1 q.2)
  let F2 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    χ' q.1 * (η q.2 ^ 2 * G (w q))
  have hF1_cont : ContinuousOn F1 K :=
    (hχ_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1).mul
      ((((hη_cont.pow 2).comp continuous_snd).continuousOn.mul
        (hG'_cont.comp hw_cont hw_pos)).mul hdu_cont)
  have hF2_cont : ContinuousOn F2 K :=
    (hχ'_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1).mul
      (((hη_cont.pow 2).comp continuous_snd).continuousOn.mul (hG_cont.comp hw_cont hw_pos))
  have hF1_int : Integrable F1 ((volume.restrict (Icc t₁ t₂)).prod
      (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hF1_cont.integrableOn_compact hK_comp).mono_set hB_sub
  have hF2_int : Integrable F2 ((volume.restrict (Icc t₁ t₂)).prod
      (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hF2_cont.integrableOn_compact hK_comp).mono_set hB_sub
  have hL_swap : ∫ t in Icc t₁ t₂, χ t * (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * G' (w (t, x)) * steklovTimeDeriv pD D s₀ x_star h t x) =
      ∫ x in Metric.ball x₀ ρ, ∫ t in Icc t₁ t₂, F1 (t, x) := by
    have hpull : ∀ t, χ t * (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * G' (w (t, x)) * steklovTimeDeriv pD D s₀ x_star h t x) =
        ∫ x in Metric.ball x₀ ρ, F1 (t, x) := fun t ↦ (integral_const_mul _ _).symm
    simp_rw [hpull]
    exact integral_integral_swap hF1_int
  have hR_swap : ∫ t in Icc t₁ t₂, χ' t * (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * G (w (t, x))) =
      ∫ x in Metric.ball x₀ ρ, ∫ t in Icc t₁ t₂, F2 (t, x) := by
    have hpull : ∀ t, χ' t * (∫ x in Metric.ball x₀ ρ, η x ^ 2 * G (w (t, x))) =
        ∫ x in Metric.ball x₀ ρ, F2 (t, x) := fun t ↦ (integral_const_mul _ _).symm
    simp_rw [hpull]
    exact integral_integral_swap hF2_int
  have hpt : ∀ x ∈ Metric.ball x₀ ρ,
      ∫ t in Icc t₁ t₂, F1 (t, x) =
        χ t₂ * (η x ^ 2 * G (w (t₂, x))) - χ t₁ * (η x ^ 2 * G (w (t₁, x))) -
          ∫ t in Icc t₁ t₂, F2 (t, x) := fun x hx ↦ by
    have hxD : x ∈ D := hball (Metric.ball_subset_ball hρR.le hx)
    have h1 : ∫ t in Icc t₁ t₂, F1 (t, x) = η x ^ 2 *
        ∫ t in t₁..t₂, χ t * G' (w (t, x)) * steklovTimeDeriv pD D s₀ x_star h t x := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₁₂,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F1]; ring
    have h2 : ∫ t in Icc t₁ t₂, F2 (t, x) = η x ^ 2 *
        ∫ t in t₁..t₂, χ' t * G (w (t, x)) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₁₂,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F2]; ring
    rw [h1, h2, steklov_time_ibp hsys hD hs₀ hh ht₁ ht₁₂ hε hx_star hxD hχ hχ'_cont hG hG'_cont]
    dsimp only [w]; ring
  have hG_int_t : ∀ t ∈ Icc t₁ t₂,
      IntegrableOn (fun x ↦ η x ^ 2 * G (w (t, x))) (Metric.ball x₀ ρ) volume := fun t ht ↦ by
    have hcont_x : ContinuousOn (fun x ↦ η x ^ 2 * G (w (t, x))) (Metric.closedBall x₀ ρ) :=
      (hη_cont.pow 2).continuousOn.mul
        (hG_cont.comp (hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩) fun x hx ↦ hw_pos (t, x) ⟨ht, hx⟩)
    exact (hcont_x.integrableOn_compact (isCompact_closedBall x₀ ρ)).mono_set
      Metric.ball_subset_closedBall
  have h1_int : IntegrableOn (fun x ↦ χ t₂ * (η x ^ 2 * G (w (t₂, x))))
      (Metric.ball x₀ ρ) volume := (hG_int_t t₂ ⟨ht₁₂, le_rfl⟩).const_mul (χ t₂)
  have h2_int : IntegrableOn (fun x ↦ χ t₁ * (η x ^ 2 * G (w (t₁, x))))
      (Metric.ball x₀ ρ) volume := (hG_int_t t₁ ⟨le_rfl, ht₁₂⟩).const_mul (χ t₁)
  have h12_int : IntegrableOn (fun x ↦ χ t₂ * (η x ^ 2 * G (w (t₂, x))) -
      χ t₁ * (η x ^ 2 * G (w (t₁, x)))) (Metric.ball x₀ ρ) volume := h1_int.sub h2_int
  rw [hL_swap, hR_swap,
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt,
    integral_sub h12_int hF2_int.integral_prod_right,
    integral_sub h1_int h2_int,
    integral_const_mul, integral_const_mul]

/-- Continuity and uniform bounds for the time-dependent tail functional
$t \mapsto \mathrm{Tail}(x_0, r_{\mathrm{in}}, R; u_h(t) + \varepsilon)$. -/
lemma ujsTail_continuousOn_and_bounds {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r_in R : ℝ}
    (hr_in : 0 < r_in) (hrR : r_in < R)
    {s₀ h a ε : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ha : 0 < a) (hε : 0 ≤ ε)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) :
    ContinuousOn (fun t ↦ ujsTail β α ψ κ x₀ r_in R
        (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε)) (Ici a) ∧
      ∀ t ∈ Ici a, 0 ≤ ujsTail β α ψ κ x₀ r_in R
        (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hadm := hsys.admissible
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M : ℝ := C_diag * (min (s₀ + a) 1) ^ (-(d : ℝ) / α) + ε
  have hM_nn : 0 ≤ M := by
    have h1 : 0 < C_diag * (min (s₀ + a) 1) ^ (-(d : ℝ) / α) :=
      mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
    dsimp only [M]; linarith
  have hw_le : ∀ t ∈ Ici a, ∀ x, steklovHeatKernel pD D s₀ x_star h t x + ε ≤ M := fun t ht x ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht
    have h1 : steklovHeatKernel pD D s₀ x_star h t x ≤
        C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α) :=
      steklovHeatKernel_le_global hsys hD hC_diag (fun hu y z ↦ (hglob hu y z).2 hD) hs₀ hh ht_pos
        x_star x
    have h2 : (min (s₀ + t) 1) ^ (-(d : ℝ) / α) ≤ (min (s₀ + a) 1) ^ (-(d : ℝ) / α) :=
      Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
        (min_le_min_right 1 (by linarith [Set.mem_Ici.mp ht]))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
          hadm.alpha_pos.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hC_diag.le
    dsimp only [M]; linarith
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r_in) := by
    rw [volume_real_ball_eq d x₀ hr_in]
    exact mul_pos (pow_pos hr_in d) (volume_real_unitBall_pos d)
  have hdom_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      M * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ r_in ×ˢ (Metric.ball x₀ R)ᶜ) (volume.prod volume) := by
    have hsep := integrable_separated_mul_jumpKernel hadm hrR (by norm_num : (0 : ℝ) ≤ 1) hM_nn
      (f := (Metric.ball x₀ r_in).indicator (fun _ ↦ (1 : ℝ)))
      (g := (Metric.ball x₀ R)ᶜ.indicator (fun _ ↦ M))
      (measurable_const.indicator Metric.isOpen_ball.measurableSet)
      (measurable_const.indicator Metric.isOpen_ball.measurableSet.compl)
      (fun x ↦ by
        by_cases hx : x ∈ Metric.ball x₀ r_in
        · rw [Set.indicator_of_mem hx, abs_one]
        · rw [Set.indicator_of_notMem hx, abs_zero]; norm_num)
      (fun y ↦ by
        by_cases hy : y ∈ (Metric.ball x₀ R)ᶜ
        · rw [Set.indicator_of_mem hy, abs_of_nonneg hM_nn]
        · rw [Set.indicator_of_notMem hy, abs_zero]; exact hM_nn)
      (fun x hx ↦ Set.indicator_of_notMem hx _)
      (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
    refine hsep.integrableOn.congr_fun (fun q hq ↦ ?_)
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
    simp [Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2]
  constructor
  · refine continuousOn_const.mul ?_
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        M * stableLikeJumpKernel β α ψ κ q.1 q.2) ?_ ?_ hdom_int ?_
    · intro t _
      exact (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).comp
        measurable_snd |>.mul hJ_meas).aestronglyMeasurable
    · intro t ht
      filter_upwards with q
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht
      have hw_nn : 0 ≤ steklovHeatKernel pD D s₀ x_star h t q.2 + ε :=
        add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2) hε
      rw [Real.norm_of_nonneg (mul_nonneg hw_nn (hJ_nn q.1 q.2))]
      exact mul_le_mul_of_nonneg_right (hw_le t ht q.2) (hJ_nn q.1 q.2)
    · filter_upwards with q
      refine ContinuousOn.mul ?_ continuousOn_const
      by_cases hy : q.2 ∈ D
      · exact ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨lt_of_lt_of_le ha ht, hy⟩).add continuousOn_const
      · refine (continuousOn_const (c := ε)).congr fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht
        rw [steklovHeatKernel_eq_zero_of_notMem hpD hs₀ hh ht_pos hy, zero_add]
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht
    refine mul_nonneg (inv_nonneg.mpr hvol_pos.le) ?_
    exact setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet.compl) fun q _ ↦
      mul_nonneg (add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2) hε)
        (hJ_nn q.1 q.2)

lemma hasDerivAt_half_max_sq (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * max s 0 ^ 2) (max y 0) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_right hy.le]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hy] with s hs
    rw [max_eq_right hs.le]; ring
  · rw [max_self]
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos zero_lt_two hc)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [max_self, zero_pow two_ne_zero, mul_zero, sub_zero, Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [max_eq_right hs0]; simp [mul_nonneg hc.le (abs_nonneg s)]
    · rw [abs_of_pos hs0] at hs
      rw [max_eq_left hs0.le, smul_zero, sub_zero, abs_of_nonneg (by positivity), abs_of_pos hs0]
      nlinarith
  · rw [max_eq_left hy.le]
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) y y := by
      convert (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ) using 1; ring
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs
    rw [max_eq_left hs.le]

/-- Spacetime integration by parts for tail-shifted De Giorgi truncations
$v(t, x) = (u_h(t, x) + \varepsilon - H(t) - k)_+$. -/
lemma steklov_shifted_degiorgi_ibp {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ R : ℝ}
    (hρR : ρ < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t₁ t₂ ε k : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : Continuous η)
    {χ χ' H H' : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc t₁ t₂, HasDerivAt χ (χ' t) t) (hχ'_cont : ContinuousOn χ' (Icc t₁ t₂))
    (hH : ∀ t ∈ Icc t₁ t₂, HasDerivAt H (H' t) t) (hH'_cont : ContinuousOn H' (Icc t₁ t₂)) :
    let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      max (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k) 0
    ∫ t in Icc t₁ t₂, χ t * (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - H' t)) =
      (1 / 2 : ℝ) * χ t₂ * (∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t₂ x ^ 2) -
      (1 / 2 : ℝ) * χ t₁ * (∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t₁ x ^ 2) -
      (1 / 2 : ℝ) * ∫ t in Icc t₁ t₂, χ' t * (∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t x ^ 2) := by
  intro v
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc t₁ t₂ ×ˢ Metric.closedBall x₀ ρ
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ht₁ hq.1.1, hball (Metric.closedBall_subset_ball hρR hq.2)⟩
  have hB_sub : Icc t₁ t₂ ×ˢ Metric.ball x₀ ρ ⊆ K :=
    Set.prod_mono Subset.rfl Metric.ball_subset_closedBall
  have hχ_cont : ContinuousOn χ (Icc t₁ t₂) := fun t ht ↦ (hχ t ht).continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn H (Icc t₁ t₂) := fun t ht ↦ (hH t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2) K :=
    ContinuousOn.sup
      (((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
        continuousOn_const).sub
        (hH_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1)).sub continuousOn_const)
      continuousOn_const
  have hdu_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovTimeDeriv pD D s₀ x_star h q.1 q.2 - H' q.1) K :=
    ((continuousOn_steklovTimeDeriv hsys hD hs₀ hh hx_star).mono hK_sub).sub
      (hH'_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1)
  let F1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    χ q.1 * (η q.2 ^ 2 * v q.1 q.2 * (steklovTimeDeriv pD D s₀ x_star h q.1 q.2 - H' q.1))
  let F2 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    χ' q.1 * (η q.2 ^ 2 * ((1 / 2 : ℝ) * v q.1 q.2 ^ 2))
  have hF1_cont : ContinuousOn F1 K :=
    (hχ_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1).mul
      ((((hη_cont.pow 2).comp continuous_snd).continuousOn.mul hv_cont).mul hdu_cont)
  have hF2_cont : ContinuousOn F2 K :=
    (hχ'_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1).mul
      (((hη_cont.pow 2).comp continuous_snd).continuousOn.mul
        (continuousOn_const.mul (hv_cont.pow 2)))
  have hF1_int : Integrable F1 ((volume.restrict (Icc t₁ t₂)).prod
      (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hF1_cont.integrableOn_compact hK_comp).mono_set hB_sub
  have hF2_int : Integrable F2 ((volume.restrict (Icc t₁ t₂)).prod
      (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hF2_cont.integrableOn_compact hK_comp).mono_set hB_sub
  have hL_swap : ∫ t in Icc t₁ t₂, χ t * (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - H' t)) =
      ∫ x in Metric.ball x₀ ρ, ∫ t in Icc t₁ t₂, F1 (t, x) := by
    have hpull : ∀ t, χ t * (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - H' t)) =
        ∫ x in Metric.ball x₀ ρ, F1 (t, x) := fun t ↦ (integral_const_mul _ _).symm
    simp_rw [hpull]
    exact integral_integral_swap hF1_int
  have hR_swap : (1 / 2 : ℝ) * ∫ t in Icc t₁ t₂, χ' t *
        (∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t x ^ 2) =
      ∫ x in Metric.ball x₀ ρ, ∫ t in Icc t₁ t₂, F2 (t, x) := by
    rw [← integral_const_mul]
    have hpull : ∀ t, (1 / 2 : ℝ) * (χ' t * (∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t x ^ 2)) =
        ∫ x in Metric.ball x₀ ρ, F2 (t, x) := fun t ↦ by
      rw [← mul_assoc, ← integral_const_mul]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
        dsimp only [F2]; ring
    simp_rw [hpull]
    exact integral_integral_swap hF2_int
  have hpt : ∀ x ∈ Metric.ball x₀ ρ,
      ∫ t in Icc t₁ t₂, F1 (t, x) =
        ((1 / 2 : ℝ) * χ t₂) * (η x ^ 2 * v t₂ x ^ 2) -
        ((1 / 2 : ℝ) * χ t₁) * (η x ^ 2 * v t₁ x ^ 2) -
        ∫ t in Icc t₁ t₂, F2 (t, x) := fun x hx ↦ by
    have hxD : x ∈ D := hball (Metric.ball_subset_ball hρR.le hx)
    have hderiv : ∀ t ∈ uIcc t₁ t₂,
        HasDerivAt (fun s ↦ χ s * (η x ^ 2 * ((1 / 2 : ℝ) * v s x ^ 2)))
          (F2 (t, x) + F1 (t, x)) t := fun t ht ↦ by
      rw [uIcc_of_le ht₁₂] at ht
      have hdu : HasDerivAt (fun s ↦ steklovHeatKernel pD D s₀ x_star h s x + ε - H s - k)
          (steklovTimeDeriv pD D s₀ x_star h t x - H' t) t :=
        (((hasDerivAt_steklovHeatKernel hsys hD hs₀ hh
          (lt_of_lt_of_le ht₁ ht.1) hx_star hxD).add_const ε).sub (hH t ht)).sub_const k
      have hG' : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * v s x ^ 2)
          (v t x * (steklovTimeDeriv pD D s₀ x_star h t x - H' t)) t := by
        simpa only [Function.comp_def, v] using
          (hasDerivAt_half_max_sq
            (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k)).comp t hdu
      have hprod := (hχ t ht).mul (hG'.const_mul (η x ^ 2))
      have hval : χ' t * (η x ^ 2 * ((1 / 2 : ℝ) * v t x ^ 2)) +
          χ t * (η x ^ 2 * (v t x * (steklovTimeDeriv pD D s₀ x_star h t x - H' t))) =
          F2 (t, x) + F1 (t, x) := by dsimp only [F1, F2]; ring
      rw [hval] at hprod
      exact hprod
    have hint1 : IntervalIntegrable (fun t ↦ F2 (t, x)) volume t₁ t₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂]
      exact (hF2_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Metric.ball_subset_closedBall hx⟩).integrableOn_Icc
    have hint2 : IntervalIntegrable (fun t ↦ F1 (t, x)) volume t₁ t₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂]
      exact (hF1_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Metric.ball_subset_closedBall hx⟩).integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_of_le ht₁₂, intervalIntegral.integral_of_le ht₁₂,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hftc
    linarith
  have hv2_int : ∀ t ∈ Icc t₁ t₂,
      IntegrableOn (fun x ↦ η x ^ 2 * v t x ^ 2) (Metric.ball x₀ ρ) volume := fun t ht ↦ by
    have hcont_x : ContinuousOn (fun x ↦ η x ^ 2 * v t x ^ 2) (Metric.closedBall x₀ ρ) :=
      (hη_cont.pow 2).continuousOn.mul
        ((hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩).pow 2)
    exact (hcont_x.integrableOn_compact (isCompact_closedBall x₀ ρ)).mono_set
      Metric.ball_subset_closedBall
  have h1_int : IntegrableOn (fun x ↦ ((1 / 2 : ℝ) * χ t₂) * (η x ^ 2 * v t₂ x ^ 2))
      (Metric.ball x₀ ρ) volume := (hv2_int t₂ ⟨ht₁₂, le_rfl⟩).const_mul _
  have h2_int : IntegrableOn (fun x ↦ ((1 / 2 : ℝ) * χ t₁) * (η x ^ 2 * v t₁ x ^ 2))
      (Metric.ball x₀ ρ) volume := (hv2_int t₁ ⟨le_rfl, ht₁₂⟩).const_mul _
  have h12_int : IntegrableOn (fun x ↦ ((1 / 2 : ℝ) * χ t₂) * (η x ^ 2 * v t₂ x ^ 2) -
      ((1 / 2 : ℝ) * χ t₁) * (η x ^ 2 * v t₁ x ^ 2)) (Metric.ball x₀ ρ) volume :=
    h1_int.sub h2_int
  rw [hL_swap, hR_swap,
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt,
    integral_sub h12_int hF2_int.integral_prod_right,
    integral_sub h1_int h2_int,
    integral_const_mul, integral_const_mul]


/-- Symmetric integral identity on $B \times B$ exchanging the first and second coordinates in
cutoff-energy integrals $\iint_{B \times B} f(y)\,(\eta(x) - \eta(y))^2 J(x, y)$. -/
lemma integral_ball_cutoff_sq_swap {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    {f η : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f q.1 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume)) :
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f q.2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) ∧
    ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        f q.2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) =
      ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        f q.1 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  have hmp := Measure.measurePreserving_swap
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hpre : Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ =
      Prod.swap ⁻¹' (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) := by ext ⟨x, y⟩; simp
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    f p.1 * (η p.1 - η p.2) ^ 2 * stableLikeJumpKernel β α ψ κ p.1 p.2
  have hsw : IntegrableOn (G ∘ Prod.swap)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) := by
    rw [hpre]
    exact (hmp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  refine ⟨hsw.congr_fun (fun q _ ↦ by
      dsimp only [Function.comp_apply, Prod.swap, G]; rw [hJ_symm q.2 q.1]; ring)
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet), ?_⟩
  calc ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        f q.2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
      = ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, G (Prod.swap q) ∂(volume.prod volume) :=
        setIntegral_congr_fun
          (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
          fun q _ ↦ by dsimp only [Prod.swap, G]; rw [hJ_symm q.2 q.1]; ring
    _ = ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, G q ∂(volume.prod volume) := by
        conv_lhs => rw [hpre]
        exact hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding G
          (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ)

end CaccioppoliHelpers

end ProbabilityTheory
